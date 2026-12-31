/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapCheck of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapMove
set_option maxHeartbeats 1800000

/-!
# the cap checker (part 3): interval traces, sector groups and the tree walk (ModSr2CapCheck)

Computable port of `brief.py` lines ~1120–1230 (`interval`, `replay`,
`region`, `active`, `consume`, `verify`) for `edges = True` certificates (all cap trees of
best.json), plus a packed `List ℕ` stream format and its parser.

## Leaf semantics (what the cap checker must prove sound)

`checkGroup box cuts δ slopes side a b u g = true` (one *sector group*) means: with
`sign = 1 − 2·side`, the convex hull of `region cuts sign a b` (cap.md §3: sectors `[a, b)` of
the simplex `ω·x = 1` on one side of the cuts) is transported by `tangent box δ` and the main
`Path` `p = mkPath … (u/1000) (slopes[side]/1000) none` exists, and:

* plain group (`GTrace.plain t`): `checkInterval p none p.left p.right t 0`;
* radial group (`GTrace.radial gu gz side main`): with the guide
  `g = mkPath … (gu/1000) 0 (some (gz/1000))` (`0 < gu`, `0 < gz < 1000`),
  `checkInterval g none g.left g.right side 0` and
  `checkInterval p (some g) p.left p.right main 0`.

`checkInterval q guide lo hi t depth` (Python `interval`) covers the closed `v`-interval
`[lo, hi]` (enclosures of the endpoints): `split` bisects at `(lo+hi)/2`, and a leaf
`leaf4 γ thr s₋ s₊` asserts that with `f` = `q.horizontal [lo,hi] γ` (or `boosted` against
the guide, which also yields the radial credit) and `(c, ratio) = q.angles f`,
`d = thr/1000` (`thr > −325`), for **both** signs (`plus = false` uses `s₋`, `plus = true` uses
`s₊`) the corner coefficients `W = corners q.box c ratio d plus q.alpha` exist and
`dual q credit lo hi W s` holds. Each leaf therefore excludes a price violation for every
`v ∈ [lo, hi]` on this hull (cap.md §§3–6, edges.md, radial.md). `leaf1 γ` asserts `f > 1`.

`walk gs gc C node pending depth` (Python `verify.walk`) checks the bisection tree of the
spectral triangle: an `ord` leaf needs every coefficient of the slack form on the cone `C`
nonnegative (ordinary test, cap.md §2); otherwise every sector group listed at the node is checked
by `gc box side a b u item` against `box = boxAt gs C`, the sectors are consumed exactly once
per side along every root-to-leaf path, and a split `(i, j)` recurses on the cones
`C.child i j` and `C.child j i` (Python `restrict(fs, i, j)` / `restrict(fs, j, i)`).
-/

/-!
# STATUS (the cap checker, cap/edges checker) — interface for the the cap checker shard files

**Proved / validated.** ModSr2CapForms/Move/Check are a full Lean port of brief.py lines 572–1285
for `edges = True` certificates (radial main path + `Auxiliary` guide; `sum_clip` is the
`Settings.sumClip` flag; the non-edges lift is not ported and makes the check fail). In the interpreter, `verifyFull`
accepts all 7 trees of best.json (P 104,580; F1a 3,728; F1b 5,345; F2a 3,195; F2b 1,576;
F3a 483; F4b 2,279 intervals, 121,186 in all). Mutating 209 random trace numbers of F3a by
`v ↦ 3v+1` makes every one fail. `walkP_of_skel` and `walkP_of_shards` (§5) are proved.

**Kernel costs (`decide +kernel`).**
* one interval inside a group, given the Box literal: ≈ 0.115 s;
* one node box (`NodeRec.boxOK`, bound bases precomputed): ≈ 0.45 s;
* ordinary leaf: ≈ 0.08 s.

## Shard-file interface (the cap checker)

Per tree `T` (P, F1a, F1b, F2a, F2b, F3a, F4b; axes, scales, cuts, `edges` settings from
the cap generator, functions `all_fans`, `primary_axes`, `family_axes`):

```
def axT : Axes := ⟨l, w, r, m, d, p, c⟩              -- primitive integers
def stT : Settings := ⟨cuts, δu, δv, slope0, slope1, sumClip⟩
def bsT : List (List ℕ) := …                          -- `bndTable (formGroups axT s0 s1 s2)`, literal
def gsT : List (ℕ × List FT) := attachB (formGroups axT s0 s1 s2) bsT
theorem T_forms : formsOK axT s0 s1 s2 = true := by decide +kernel
theorem T_wf : groupsWF gsT = true := by decide +kernel
theorem T_cuts : (decide (2 ≤ stT.cuts.length) && stT.cuts.all (fun x => decide (0 < x) && decide (x < 1000))) = true
```

Node records and group records, in a run of files (≈ 300 s kernel each):

```
def boxT_k : Box := ⟨⟨lo,hi⟩, …⟩                      -- 21 fields in `Box` order
def recsT_f : List NodeRec := [⟨cone, boxT_k, s0Headers, s1Headers⟩, …]   -- DFS order
theorem recsT_f_box_c : ((recsT_f.drop i).take n).all (NodeRec.boxOK gsT) = true := by decide +kernel
def grpsT_f : List GroupRec := [⟨boxT_k, side, ⟨a, b, u, stream⟩⟩, …]      -- same order
theorem grpsT_f_c : ((grpsT_f.drop i).take n).all (GroupRec.ok stT) = true := by decide +kernel
```

* `cone` is `Cone3` (vertices in original coordinates: root `Cone3.root`, a split `(i, j)` goes
  left to `C.child i j` and right to `C.child j i`).
* Headers are `Item Unit` `⟨a, b, u, ()⟩`. A node lists its side-0 groups, then its side-1 groups,
  in the order of best.json.
* `GroupRec.it.data` is the `GTrace` stream: `enc_group(item)[3:]` of gen_cap.py, i.e.
  `0 trace` or `1 gu gz trace trace`, where trace := `0 trace trace | 1 ⟨γ⟩ | 2 ⟨γ⟩ ⟨thr⟩ spec spec`
  and spec := `0 ⟨θ⟩ ⟨v0⟩ ⟨v1⟩ ⟨v2⟩ | 1 ⟨θ⟩ ⟨u0⟩ ⟨u1⟩ ⟨u2⟩ ⟨w0⟩ ⟨w1⟩ ⟨w2⟩`, `⟨z⟩` zigzag (`2z`/`−2z−1`).
  Pack 50–100 intervals per `grps…` theorem; a large node may span several theorems.

One skeleton per tree (a `Node Unit` term: `.ord`, `.leaf s0 s1`, `.split s0 s1 i j l r`):

```
def skelT : Node Unit := …
def recsT : List NodeRec := recsT_1 ++ recsT_2 ++ …
def grpsT : List GroupRec := grpsT_1 ++ …
theorem T_skel : skelOK gsT Cone3.root skelT (List.range (n-1), List.range (n-1)) 0 = true
theorem T_collect : collect Cone3.root skelT = recsT.map NodeRec.strip
theorem T_link : recsT.flatMap NodeRec.flat = grpsT.map GroupRec.strip
```

(`n = stT.cuts.length`; all by `decide +kernel`.) Then `treeCert_of_shards` (Bool `.all` form;
`recsT`/`grpsT` joined by `++`, split with `List.all_append`) gives
`TreeCert stT axT s0 s1 s2 bsT skelT`, whose `walk` field is
`walkP gsT (GroupCertified stT) Cone3.root skelT pending0 0`, the statement the final theorem consumes.
Turn the `all … = true` facts into `∀ r ∈ recsT, …` with `List.all_eq_true`,
`List.mem_append`, and `List.mem_of_mem_take`/`List.mem_of_mem_drop` over a covering of
index ranges.

**Box soundness (done, ModSr2CapFormsSound).** `boxAt_sound` (`BoxSem`, field by field),
`ratioHull_sound`, `nonnegAt_sound` (for `ordinaryAt` and `formsOK`), `groupsWF_ok`.

**Remaining (the cap checker scope).** Nothing is open in the checker itself. Not yet exercised in the kernel:
`skelOK`/`collect`/`T_link` on a full tree.

**Pitfalls.** Iterated `split_ij` restriction is exponential in the kernel (lazy rows): never use it
for boxes. Keep `Node` non-nested (structural recursion). `decide +kernel` on `Box` equality uses
the derived `DecidableEq`.
-/

namespace APSPResearch
namespace Modular
namespace Sr2Cap

open SrIval Ck

/-! ## §1. Traces -/

/-- An angular interval trace (Python `interval` data). -/
inductive Trace
  | split (l r : Trace)
  | leaf1 (gamma : ℤ)
  | leaf4 (gamma thr : ℤ) (minus plus : Spec)
  /-- free split point (CERTOPT SPLIT_SPEC): split `[lo, hi]` at `cutPt lo hi k` -/
  | cut (k : ℕ) (l r : Trace)
  deriving Repr

/-- The split point of `cut k`: `lo.hi + ⌊(hi.lo − lo.hi)·k / 1024⌋` (raw ticks, a point). -/
def cutPt (lo hi : SrIval) (k : ℕ) : SrIval := pt (lo.hi + (hi.lo - lo.hi) * (k : ℤ) / 1024)

/-- A sector-group trace (Python `replay` data). -/
inductive GTrace
  | plain (t : Trace)
  | radial (gu gz : ℤ) (side main : Trace)
  deriving Repr

/-- Python `threshold_floor`. -/
def thresholdFloor : ℤ := -325

/-- The leaf test of `interval` (both signs, after `f` and the credit are known). -/
def leafOK (q : Path) (credit lo hi f : SrIval) (thr : ℤ) (sm sp : Spec) : Bool :=
  match q.angles f with
  | none => false
  | some (c, ratio) =>
    decide (thresholdFloor < thr) &&
    let d := ofQ thr 1000
    (match corners q.box c ratio d false q.alpha with
     | some W => dual q credit lo hi W sm
     | none => false) &&
    (match corners q.box c ratio d true q.alpha with
     | some W => dual q credit lo hi W sp
     | none => false)

/-- Python `interval(move, lo, hi, data, depth, guide)`; `cut` is CERTOPT's free split
(py/sr.py, `len(tr) == 3`). -/
def checkInterval (q : Path) (guide : Option Path) : SrIval → SrIval → Trace → ℕ → Bool
  | lo, hi, .split l r, depth =>
    decide (depth ≤ 16) &&
    let mid := divN (add lo hi) 2
    checkInterval q guide lo mid l (depth + 1) && checkInterval q guide mid hi r (depth + 1)
  | lo, hi, .cut k l r, depth =>
    decide (depth ≤ 16) &&
    ((decide (0 < k) && decide (k < 1024) && decide (lo.hi ≤ hi.lo)) &&
    (checkInterval q guide lo (cutPt lo hi k) l (depth + 1) &&
      checkInterval q guide (cutPt lo hi k) hi r (depth + 1)))
  | lo, hi, .leaf1 gamma, depth =>
    decide (depth ≤ 16) &&
    let fc := match guide with
      | none => (q.horizontal [lo, hi] (ofQ gamma unitZ)).map (fun f => (f, ofI 0))
      | some g => q.boosted g [lo, hi] (ofQ gamma unitZ)
    match fc with
    | some (f, _) => decide (srTick < f.lo)
    | none => false
  | lo, hi, .leaf4 gamma thr sm sp, depth =>
    decide (depth ≤ 16) &&
    let fc := match guide with
      | none => (q.horizontal [lo, hi] (ofQ gamma unitZ)).map (fun f => (f, ofI 0))
      | some g => q.boosted g [lo, hi] (ofQ gamma unitZ)
    match fc with
    | some (f, credit) => leafOK q credit lo hi f thr sm sp
    | none => false

/-! ## §2. Sector groups -/

/-- Python `region(cuts, sign, a, b)`: the cut vertices `j = a..b` and the ends. -/
def region (cuts : List ℤ) (sign : ℤ) (a b : ℕ) : List V3 :=
  let n : ℤ := cuts.length - 1
  let vertex (j : ℕ) (p : SrIval) : V3 :=
    let t := ofQ j n
    ⟨p, mul (isub 1 p) t, mul (isub 1 p) (isub 1 t)⟩
  let boundary := (List.range (b + 1 - a)).map fun k =>
    vertex (a + k) (ofQ (cuts.getD (a + k) 0) 1000)
  let ends := if sign = 1 then [vertex a (ofI 0), vertex b (ofI 0)]
    else [⟨ofI 1, ofI 0, ofI 0⟩]
  boundary ++ ends

/-- The cap parameters of one tree (`edges` settings). -/
structure Settings where
  cuts : List ℤ
  du : ℤ
  dv : ℤ
  slope0 : ℤ
  slope1 : ℤ
  /-- Python `edges.sum_clip` (cap.md §4): `set_angles` with the long-side sum. -/
  sumClip : Bool
  deriving Repr

/-- Python `replay` on one sector group (`make_move` then `replay`). -/
def checkGroup (st : Settings) (box : Box) (side a b u : ℕ) (g : GTrace) : Bool :=
  let sign : ℤ := 1 - 2 * (side : ℤ)
  let slope := if side = 0 then st.slope0 else st.slope1
  match tangent box st.du st.dv (region st.cuts sign a b) with
  | none => false
  | some (sbox, pts) =>
    match mkPath sbox pts sign (ofQ u 1000) (ofQ slope 1000) none st.sumClip with
    | none => false
    | some p =>
      match g with
      | .plain t => checkInterval p none p.left p.right t 0
      | .radial gu gz side main =>
        decide (0 < gu) && decide (0 < gz) && decide (gz < 1000) &&
        match mkPath sbox pts sign (ofQ gu 1000) (ofI 0) (some (ofQ gz 1000)) st.sumClip with
        | none => false
        | some gp => checkInterval gp none gp.left gp.right side 0 &&
            checkInterval p (some gp) p.left p.right main 0

/-! ## §3. The bisection tree of the spectral triangle (`verify.walk`) -/

/-- One sector group at a node: sectors `[a, b)` with step `u` and its payload. -/
structure Item (α : Type) where
  a : ℕ
  b : ℕ
  u : ℕ
  data : α
  deriving Repr, DecidableEq

/-- A node of the price tree: `ord` (ordinary triangle), `leaf s0 s1` (the groups of both sides,
no split; Python `len(data) == 2`) or `split s0 s1 i j left right` (Python `len(data) == 6`). -/
inductive Node (α : Type)
  | ord
  | leaf (s0 s1 : List (Item α))
  | split (s0 s1 : List (Item α)) (i j : ℕ) (l r : Node α)
  deriving Repr

/-- Python `consume(todo, a, b, step)` on a list of pending sectors. -/
def consume (todo : List ℕ) (a b u : ℕ) : Option (List ℕ) :=
  if a < b && 0 < u && (List.range (b - a)).all (fun k => todo.contains (a + k)) then
    some (todo.filter fun j => !(a ≤ j && j < b))
  else none

def consumeAll {α : Type} (todo : List ℕ) : List (Item α) → Option (List ℕ)
  | [] => some todo
  | it :: rest => do consumeAll (← consume todo it.a it.b it.u) rest

/-- Python `verify.walk`, parameterized by the group check `gc box side item`; the forms on a
node are those of `gs` on the cone `C` (Python's iterated `restrict`). -/
def walk {α : Type} (gs : List (ℕ × List FT)) (gc : Box → ℕ → Item α → Bool) :
    Cone3 → Node α → List ℕ × List ℕ → ℕ → Bool
  | C, .ord, _, depth => decide (depth ≤ 36) && ordinaryAt gs C
  | C, .leaf s0 s1, (p0, p1), depth =>
    decide (depth ≤ 36) &&
    (match consumeAll p0 s0, consumeAll p1 s1 with
     | some t0, some t1 =>
       (if s0.isEmpty && s1.isEmpty then true else
         match boxAt gs C with
         | some box => s0.all (gc box 0) && s1.all (gc box 1)
         | none => false) &&
       t0.isEmpty && t1.isEmpty
     | _, _ => false)
  | C, .split s0 s1 i j l r, (p0, p1), depth =>
    decide (depth ≤ 36) &&
    (match consumeAll p0 s0, consumeAll p1 s1 with
     | some t0, some t1 =>
       (if s0.isEmpty && s1.isEmpty then true else
         match boxAt gs C with
         | some box => s0.all (gc box 0) && s1.all (gc box 1)
         | none => false) &&
       !(t0.isEmpty && t1.isEmpty) && decide (i < 3) && decide (j < 3) && decide (i ≠ j) &&
       walk gs gc (C.child i j) l (t0, t1) (depth + 1) &&
       walk gs gc (C.child j i) r (t0, t1) (depth + 1)
     | _, _ => false)

/-- Python `verify(axes, proof)`: cuts in `(0, 1000)`, at least two, the `forms` checks, and the
walk from the root cone with all sectors pending on both sides. -/
def verify {α : Type} (gc : Box → ℕ → Item α → Bool) (ax : Axes) (s0 s1 s2 : ℤ)
    (bs : List (List ℕ)) (cuts : List ℤ) (root : Node α) : Bool :=
  decide (2 ≤ cuts.length) && cuts.all (fun x => decide (0 < x) && decide (x < 1000)) &&
  formsOK ax s0 s1 s2 && groupsWF (attachB (formGroups ax s0 s1 s2) bs) &&
  walk (attachB (formGroups ax s0 s1 s2) bs) gc Cone3.root root
    (List.range (cuts.length - 1), List.range (cuts.length - 1)) 0

/-- The full checker: every group checked by `checkGroup`. -/
def verifyFull (st : Settings) (ax : Axes) (s0 s1 s2 : ℤ) (root : Node GTrace) : Bool :=
  verify (fun box side it => checkGroup st box side it.a it.b it.u it.data) ax s0 s1 s2
    (bndTable (formGroups ax s0 s1 s2)) st.cuts root

/-! ## §4. Packed streams (`List ℕ`, zigzag integers)

Grammar (all entries natural numbers; `⟨z⟩` is the zigzag code `2z` / `−2z−1`):
* spec  := `0 ⟨θ⟩ ⟨v0⟩ ⟨v1⟩ ⟨v2⟩` | `1 ⟨θ⟩ ⟨u0⟩ ⟨u1⟩ ⟨u2⟩ ⟨w0⟩ ⟨w1⟩ ⟨w2⟩`
* trace := `0 trace trace` | `1 ⟨γ⟩` | `2 ⟨γ⟩ ⟨thr⟩ spec spec` | `3 k trace trace` (`k` plain)
* group := `a b u 0 trace` | `a b u 1 gu gz trace trace`
-/

def unzz (n : ℕ) : ℤ := if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -(((n + 1) / 2 : ℕ) : ℤ)

def parseSpec : List ℕ → Option (Spec × List ℕ)
  | 0 :: t :: v0 :: v1 :: v2 :: rest => some (.direct (unzz t) (unzz v0) (unzz v1) (unzz v2), rest)
  | 1 :: t :: u0 :: u1 :: u2 :: w0 :: w1 :: w2 :: rest =>
    some (.inter (unzz t) (unzz u0) (unzz u1) (unzz u2) (unzz w0) (unzz w1) (unzz w2), rest)
  | _ => none

def parseTrace : ℕ → List ℕ → Option (Trace × List ℕ)
  | 0, _ => none
  | _ + 1, 1 :: g :: rest => some (.leaf1 (unzz g), rest)
  | _ + 1, 2 :: g :: thr :: rest => do
    let (sm, rest) ← parseSpec rest
    let (sp, rest) ← parseSpec rest
    pure (.leaf4 (unzz g) (unzz thr) sm sp, rest)
  | fuel + 1, 0 :: rest => do
    let (l, rest) ← parseTrace fuel rest
    let (r, rest) ← parseTrace fuel rest
    pure (.split l r, rest)
  | fuel + 1, 3 :: k :: rest => do
    let (l, rest) ← parseTrace fuel rest
    let (r, rest) ← parseTrace fuel rest
    pure (.cut k l r, rest)
  | _ + 1, _ => none

/-- Parse one group `a b u kind …`. -/
def parseGroup (s : List ℕ) : Option (Item GTrace × List ℕ) :=
  match s with
  | a :: b :: u :: 0 :: rest => do
    let (t, rest) ← parseTrace 40 rest
    pure (⟨a, b, u, .plain t⟩, rest)
  | a :: b :: u :: 1 :: gu :: gz :: rest => do
    let (t1, rest) ← parseTrace 40 rest
    let (t2, rest) ← parseTrace 40 rest
    pure (⟨a, b, u, .radial gu gz t1 t2⟩, rest)
  | _ => none

/-- Parse a list of consecutive groups (until the stream is exhausted). -/
def parseGroups : ℕ → List ℕ → Option (List (Item GTrace))
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, s => do
    let (g, rest) ← parseGroup s
    let gs ← parseGroups fuel rest
    pure (g :: gs)

/-- Parse `n` consecutive groups. -/
def parseGroupsN : ℕ → List ℕ → Option (List (Item GTrace) × List ℕ)
  | 0, s => some ([], s)
  | n + 1, s => do
    let (g, rest) ← parseGroup s
    let (gs, rest) ← parseGroupsN n rest
    pure (g :: gs, rest)

/-- Parse a tree: `node := 0 | 1 n0 group* n1 group* (0 | 1 i j node node)`. -/
def parseNode : ℕ → List ℕ → Option (Node GTrace × List ℕ)
  | 0, _ => none
  | _ + 1, 0 :: rest => some (.ord, rest)
  | fuel + 1, 1 :: n0 :: rest => do
    let (s0, rest) ← parseGroupsN n0 rest
    match rest with
    | n1 :: rest =>
      let (s1, rest) ← parseGroupsN n1 rest
      match rest with
      | 0 :: rest => pure (.leaf s0 s1, rest)
      | 1 :: i :: j :: rest =>
        let (l, rest) ← parseNode fuel rest
        let (r, rest) ← parseNode fuel rest
        pure (.split s0 s1 i j l r, rest)
      | _ => none
    | [] => none
  | _ + 1, _ => none

/-! ## §5. The sharded interface (skeleton + node records + group shards)

The full tree is replayed in three independent kinds of kernel facts (see the STATUS note):

1. one **skeleton** check per tree: `skelOK gs Cone3.root skel pending0 0 = true` (structure,
   sector consumption, ordinary leaves) and `collect Cone3.root skel = recs.map NodeRec.strip`;
2. **box** checks: `NodeRec.boxOK gs r = true` for every node record `r ∈ recs`;
3. **group** checks: `GroupRec.ok st g = true` for every group record `g`, where the group
   records, stripped of their traces, list exactly the items of the node records in order
   (`recs.flatMap NodeRec.flat = grps.map GroupRec.strip`).

`walkP_of_shards` turns these into `walkP gs (GroupCertified st) Cone3.root skel pending0 0`. -/

/-- Python `verify.walk` as a proposition, with the group obligations `P box side item`. -/
def walkP (gs : List (ℕ × List FT)) (P : Box → ℕ → Item Unit → Prop) :
    Cone3 → Node Unit → List ℕ × List ℕ → ℕ → Prop
  | C, .ord, _, depth => depth ≤ 36 ∧ ordinaryAt gs C = true
  | C, .leaf s0 s1, (p0, p1), depth =>
    depth ≤ 36 ∧ ∃ t0 t1, consumeAll p0 s0 = some t0 ∧ consumeAll p1 s1 = some t1 ∧
      ((s0 ≠ [] ∨ s1 ≠ []) → ∃ box, boxAt gs C = some box ∧ (∀ it ∈ s0, P box 0 it) ∧
        (∀ it ∈ s1, P box 1 it)) ∧ t0 = [] ∧ t1 = []
  | C, .split s0 s1 i j l r, (p0, p1), depth =>
    depth ≤ 36 ∧ ∃ t0 t1, consumeAll p0 s0 = some t0 ∧ consumeAll p1 s1 = some t1 ∧
      ((s0 ≠ [] ∨ s1 ≠ []) → ∃ box, boxAt gs C = some box ∧ (∀ it ∈ s0, P box 0 it) ∧
        (∀ it ∈ s1, P box 1 it)) ∧
      ¬(t0 = [] ∧ t1 = []) ∧ i < 3 ∧ j < 3 ∧ i ≠ j ∧
      walkP gs P (C.child i j) l (t0, t1) (depth + 1) ∧
      walkP gs P (C.child j i) r (t0, t1) (depth + 1)

/-- A group is certified against `box` if some trace passes `checkGroup`. -/
def GroupCertified (st : Settings) (box : Box) (side : ℕ) (it : Item Unit) : Prop :=
  ∃ g, checkGroup st box side it.a it.b it.u g = true

/-- The skeleton check: everything of `walk` except the boxes and the groups. -/
def skelOK (gs : List (ℕ × List FT)) : Cone3 → Node Unit → List ℕ × List ℕ → ℕ → Bool
  | C, .ord, _, depth => decide (depth ≤ 36) && ordinaryAt gs C
  | _, .leaf s0 s1, (p0, p1), depth =>
    decide (depth ≤ 36) &&
    (match consumeAll p0 s0, consumeAll p1 s1 with
     | some t0, some t1 => t0.isEmpty && t1.isEmpty
     | _, _ => false)
  | C, .split s0 s1 i j l r, (p0, p1), depth =>
    decide (depth ≤ 36) &&
    (match consumeAll p0 s0, consumeAll p1 s1 with
     | some t0, some t1 =>
       !(t0.isEmpty && t1.isEmpty) && decide (i < 3) && decide (j < 3) && decide (i ≠ j) &&
       skelOK gs (C.child i j) l (t0, t1) (depth + 1) &&
       skelOK gs (C.child j i) r (t0, t1) (depth + 1)
     | _, _ => false)

/-- The node itself, if it has groups. -/
def collectHere (C : Cone3) (s0 s1 : List (Item Unit)) :
    List (Cone3 × List (Item Unit) × List (Item Unit)) :=
  if s0.isEmpty && s1.isEmpty then [] else [(C, s0, s1)]

/-- The nodes with groups, in depth-first order (node, left subtree, right subtree). -/
def collect : Cone3 → Node Unit → List (Cone3 × List (Item Unit) × List (Item Unit))
  | _, .ord => []
  | C, .leaf s0 s1 => collectHere C s0 s1
  | C, .split s0 s1 i j l r =>
    collectHere C s0 s1 ++ (collect (C.child i j) l ++ collect (C.child j i) r)

/-- A node record: its cone, its box literal and the headers of its groups. -/
structure NodeRec where
  cone : Cone3
  box : Box
  s0 : List (Item Unit)
  s1 : List (Item Unit)

def NodeRec.strip (r : NodeRec) : Cone3 × List (Item Unit) × List (Item Unit) := (r.cone, r.s0, r.s1)

/-- The box check of one node record. -/
def NodeRec.boxOK (gs : List (ℕ × List FT)) (r : NodeRec) : Bool := boxAt gs r.cone == some r.box

/-- The group headers of a node record, each with its box and side. -/
def NodeRec.flat (r : NodeRec) : List (Box × ℕ × Item Unit) :=
  r.s0.map (fun it => (r.box, 0, it)) ++ r.s1.map (fun it => (r.box, 1, it))

/-- A group record: box, side, and the group with its packed trace (`GTrace` stream:
`0 trace` or `1 gu gz trace trace`, see §4). -/
structure GroupRec where
  box : Box
  side : ℕ
  it : Item (List ℕ)

def GroupRec.strip (g : GroupRec) : Box × ℕ × Item Unit := (g.box, g.side, ⟨g.it.a, g.it.b, g.it.u, ()⟩)

/-- Parse a whole `GTrace` stream (`kind …`, nothing left over). -/
def parseGT (s : List ℕ) : Option GTrace :=
  match s with
  | 0 :: rest =>
    match parseTrace 40 rest with
    | some (t, []) => some (.plain t)
    | _ => none
  | 1 :: gu :: gz :: rest =>
    match parseTrace 40 rest with
    | some (t1, rest) =>
      match parseTrace 40 rest with
      | some (t2, []) => some (.radial gu gz t1 t2)
      | _ => none
    | none => none
  | _ => none

/-- The check of one group record. -/
def GroupRec.ok (st : Settings) (g : GroupRec) : Bool :=
  match parseGT g.it.data with
  | some t => checkGroup st g.box g.side g.it.a g.it.b g.it.u t
  | none => false

private lemma collectHere_mem {C : Cone3} {s0 s1 : List (Item Unit)} (hne : s0 ≠ [] ∨ s1 ≠ []) :
    (C, s0, s1) ∈ collectHere C s0 s1 := by
  have hb : (s0.isEmpty && s1.isEmpty) = false := by
    rcases hne with h' | h' <;> cases s0 <;> cases s1 <;> simp_all
  simp [collectHere, hb]

private lemma consumePair_cases {α : Type} {p0 p1 : List ℕ} {s0 s1 : List (Item α)} {k : List ℕ → List ℕ → Bool}
    (h : (match consumeAll p0 s0, consumeAll p1 s1 with
      | some t0, some t1 => k t0 t1
      | _, _ => false) = true) :
    ∃ t0 t1, consumeAll p0 s0 = some t0 ∧ consumeAll p1 s1 = some t1 ∧ k t0 t1 = true := by
  cases h0 : consumeAll p0 s0 with
  | none => rw [h0] at h; simp at h
  | some t0 =>
    cases h1 : consumeAll p1 s1 with
    | none => rw [h0, h1] at h; simp at h
    | some t1 => rw [h0, h1] at h; exact ⟨t0, t1, rfl, rfl, h⟩

/-- Skeleton plus node-level facts give `walkP`. -/
theorem walkP_of_skel (gs : List (ℕ × List FT)) (P : Box → ℕ → Item Unit → Prop)
    (t : Node Unit) : ∀ (C : Cone3) (p : List ℕ × List ℕ) (depth : ℕ),
    skelOK gs C t p depth = true →
    (∀ x ∈ collect C t, ∃ box, boxAt gs x.1 = some box ∧ (∀ it ∈ x.2.1, P box 0 it) ∧
      (∀ it ∈ x.2.2, P box 1 it)) →
    walkP gs P C t p depth := by
  induction t with
  | ord =>
    intro C p depth h _
    simp only [skelOK, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [walkP]
    exact h
  | leaf s0 s1 =>
    intro C p depth h hx
    obtain ⟨p0, p1⟩ := p
    simp only [skelOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hd, h⟩ := h
    obtain ⟨t0, t1, h0, h1, h⟩ := consumePair_cases h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    simp only [walkP]
    exact ⟨hd, t0, t1, h0, h1, fun hne => hx (C, s0, s1) (collectHere_mem hne), h⟩
  | split s0 s1 i j l r ihl ihr =>
    intro C p depth h hx
    obtain ⟨p0, p1⟩ := p
    simp only [skelOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hd, h⟩ := h
    obtain ⟨t0, t1, h0, h1, h⟩ := consumePair_cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hne, hi⟩, hj⟩, hij⟩, hl⟩, hr⟩ := h
    simp only [walkP]
    refine ⟨hd, t0, t1, h0, h1, fun hn => hx (C, s0, s1) (List.mem_append_left _ (collectHere_mem hn)),
      ?_, hi, hj, hij, ?_, ?_⟩
    · intro ⟨e0, e1⟩; subst e0; subst e1; simp at hne
    · refine ihl _ _ _ hl (fun x hxm => hx x ?_)
      exact List.mem_append_right _ (List.mem_append_left _ hxm)
    · refine ihr _ _ _ hr (fun x hxm => hx x ?_)
      exact List.mem_append_right _ (List.mem_append_right _ hxm)

/-- The sharded facts give `walkP` with certified groups. -/
theorem walkP_of_shards (st : Settings) (gs : List (ℕ × List FT)) (C : Cone3) (t : Node Unit)
    (p : List ℕ × List ℕ) (recs : List NodeRec) (grps : List GroupRec)
    (hskel : skelOK gs C t p 0 = true)
    (hcol : collect C t = recs.map NodeRec.strip)
    (hbox : ∀ r ∈ recs, r.boxOK gs = true)
    (hlink : recs.flatMap NodeRec.flat = grps.map GroupRec.strip)
    (hgrp : ∀ g ∈ grps, g.ok st = true) :
    walkP gs (GroupCertified st) C t p 0 := by
  have hcert : ∀ r ∈ recs, ∀ side it, (r.box, side, it) ∈ r.flat → GroupCertified st r.box side it := by
    intro r hr side it hmem
    have h1 : (r.box, side, it) ∈ grps.map GroupRec.strip := by
      rw [← hlink]; exact List.mem_flatMap.mpr ⟨r, hr, hmem⟩
    obtain ⟨g, hg, hgs⟩ := List.mem_map.mp h1
    have hok := hgrp g hg
    unfold GroupRec.ok at hok
    simp only [GroupRec.strip, Prod.mk.injEq] at hgs
    obtain ⟨hb, hs, hi⟩ := hgs
    cases hp : parseGT g.it.data with
    | none => rw [hp] at hok; cases hok
    | some tr =>
      rw [hp] at hok
      refine ⟨tr, ?_⟩
      rw [← hb, ← hs, ← hi]
      exact hok
  refine walkP_of_skel gs _ t C p 0 hskel (fun x hx => ?_)
  rw [hcol] at hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  refine ⟨r.box, ?_, ?_, ?_⟩
  · have := hbox r hr
    simp only [NodeRec.boxOK, beq_iff_eq] at this
    exact this
  · intro it hit
    exact hcert r hr 0 it (List.mem_append_left _ (List.mem_map.mpr ⟨it, hit, rfl⟩))
  · intro it hit
    exact hcert r hr 1 it (List.mem_append_right _ (List.mem_map.mpr ⟨it, hit, rfl⟩))

/-- The `Bool`-`all` form of `walkP_of_shards` (split `recs`/`grps` into per-file lists joined
by `++`; `List.all_append` splits the hypotheses). -/
theorem walkP_of_shards_all (st : Settings) (gs : List (ℕ × List FT)) (C : Cone3) (t : Node Unit)
    (p : List ℕ × List ℕ) (recs : List NodeRec) (grps : List GroupRec)
    (hskel : skelOK gs C t p 0 = true)
    (hcol : collect C t = recs.map NodeRec.strip)
    (hbox : recs.all (NodeRec.boxOK gs) = true)
    (hlink : recs.flatMap NodeRec.flat = grps.map GroupRec.strip)
    (hgrp : grps.all (GroupRec.ok st) = true) :
    walkP gs (GroupCertified st) C t p 0 :=
  walkP_of_shards st gs C t p recs grps hskel hcol (List.all_eq_true.mp hbox) hlink
    (List.all_eq_true.mp hgrp)

/-- Everything certified for one tree: Python `verify(axes, proof)` with the groups certified
by `checkGroup`. -/
structure TreeCert (st : Settings) (ax : Axes) (s0 s1 s2 : ℤ) (bs : List (List ℕ))
    (skel : Node Unit) : Prop where
  cuts_len : 2 ≤ st.cuts.length
  cuts_range : ∀ x ∈ st.cuts, 0 < x ∧ x < 1000
  forms : formsOK ax s0 s1 s2 = true
  wf : groupsWF (attachB (formGroups ax s0 s1 s2) bs) = true
  walk : walkP (attachB (formGroups ax s0 s1 s2) bs) (GroupCertified st) Cone3.root skel
    (List.range (st.cuts.length - 1), List.range (st.cuts.length - 1)) 0

/-- The per-tree top theorem from the shard facts (all hypotheses are `decide +kernel` facts). -/
theorem treeCert_of_shards (st : Settings) (ax : Axes) (s0 s1 s2 : ℤ) (bs : List (List ℕ))
    (skel : Node Unit) (recs : List NodeRec) (grps : List GroupRec)
    (hcuts : (decide (2 ≤ st.cuts.length) &&
      st.cuts.all (fun x => decide (0 < x) && decide (x < 1000))) = true)
    (hforms : formsOK ax s0 s1 s2 = true)
    (hwf : groupsWF (attachB (formGroups ax s0 s1 s2) bs) = true)
    (hskel : skelOK (attachB (formGroups ax s0 s1 s2) bs) Cone3.root skel
      (List.range (st.cuts.length - 1), List.range (st.cuts.length - 1)) 0 = true)
    (hcol : collect Cone3.root skel = recs.map NodeRec.strip)
    (hbox : recs.all (NodeRec.boxOK (attachB (formGroups ax s0 s1 s2) bs)) = true)
    (hlink : recs.flatMap NodeRec.flat = grps.map GroupRec.strip)
    (hgrp : grps.all (GroupRec.ok st) = true) :
    TreeCert st ax s0 s1 s2 bs skel := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcuts
  exact ⟨hcuts.1, hcuts.2, hforms, hwf,
    walkP_of_shards_all st _ _ skel _ recs grps hskel hcol hbox hlink hgrp⟩

end Sr2Cap
end Modular
end APSPResearch
