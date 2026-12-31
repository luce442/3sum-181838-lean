/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapKBoxEq of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapKBoxF
import Submission.Egret.ModSr2CapKZEq
set_option maxHeartbeats 1800000

/-! # CapK (part 6): the fast box check equals `NodeRec.boxOK` -/

namespace APSPResearch.Modular.Sr2Cap.CapK

open SrIval

theorem kvpLoop_eq (d k : ℕ) (acc : List ℕ) :
    kvpLoop d k acc = (List.range k).filter (fun f => decide (f / (d + 1) + f % (d + 1) ≤ d)) ++ acc := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    show kvpLoop d k (bsel (kvpTest d k) (k :: acc) acc) = _
    rw [ih, List.range_succ, List.filter_append, List.append_assoc]
    congr 1
    have : kvpTest d k = decide (k / (d + 1) + k % (d + 1) ≤ d) := by
      show Nat.ble (k / (d + 1) + k % (d + 1)) d = _
      rw [Bool.eq_iff_iff, Nat.ble_eq]; simp
    cases h : decide (k / (d + 1) + k % (d + 1) ≤ d) <;> simp_all [bsel]

theorem kValidPos_eq (d : ℕ) : kValidPos d = validPos d := by
  rw [kValidPos, kvpLoop_eq, List.append_nil]; rfl

theorem kratTick_eq (hx hy x y : ℕ) :
    ((kratTick hx hy x y).1.dec, (kratTick hx hy x y).2.dec) = ratTick hx hy x y := by
  unfold kratTick ratTick
  cases h : Nat.ble hx x <;> simp [bsel, h, Zp.dec, Int.negOfNat_eq]

/-- proof device: the accumulator update of `khullS` -/
noncomputable def kacc (r : Zp × Zp) (acc : Option (Zp × Zp)) : Option (Zp × Zp) :=
  @Option.rec (Zp × Zp) (fun _ => Option (Zp × Zp)) (some r)
    (fun q => some (zmin r.1 q.1, zmax q.2 r.2)) acc

def dz (q : Zp × Zp) : ℤ × ℤ := (q.1.dec, q.2.dec)

def mergeO : Option (ℤ × ℤ) → ℤ × ℤ → ℤ × ℤ
  | none, h => h
  | some a, h => (min h.1 a.1, max a.2 h.2)

theorem pick_eq (r q : Zp × Zp) (k : Option (Zp × Zp) → Option (Zp × Zp)) :
    bsel (zle r.1 q.1) (bsel (zle q.2 r.2) (k (some r)) (k (some (r.1, q.2))))
      (bsel (zle q.2 r.2) (k (some (q.1, r.2))) (k (some q))) =
    k (some (zmin r.1 q.1, zmax q.2 r.2)) := by
  unfold zmin zmax
  cases zle r.1 q.1 <;> cases zle q.2 r.2 <;> rfl

theorem khullS_cons (Wn Wd mn md hn hd Mn Md f : ℕ) (fs : List ℕ) (acc : Option (Zp × Zp)) :
    khullS Wn Wd mn md hn hd Mn Md (f :: fs) acc =
      bsel (Nat.blt hd (digit Wd md Md f))
        (khullS Wn Wd mn md hn hd Mn Md fs
          (kacc (kratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f)) acc)) none := by
  cases acc with
  | none => rfl
  | some q =>
    show bsel _ _ none = bsel _ _ none
    congr 1
    exact pick_eq _ _ _

theorem kacc_dz (r : Zp × Zp) (acc : Option (Zp × Zp)) :
    (kacc r acc).map dz = some (mergeO (acc.map dz) (dz r)) := by
  cases acc with
  | none => rfl
  | some q =>
    simp only [kacc, Option.map_some, mergeO, dz, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rw [dec_zmin]
    · rw [dec_zmax]

theorem khullS_spec (Wn Wd mn md hn hd Mn Md : ℕ) (l : List ℕ) :
    ∀ acc, l ≠ [] → (khullS Wn Wd mn md hn hd Mn Md l acc).map dz =
      (hullList Wn Wd mn md hn hd Mn Md l).map (mergeO (acc.map dz)) := by
  induction l with
  | nil => intro _ h; exact absurd rfl h
  | cons f fs ih =>
    intro acc _
    rw [khullS_cons, hullList]
    cases hb : Nat.blt hd (digit Wd md Md f)
    · simp [bsel, hb]
    · simp only [bsel, if_true]
      have hr : dz (kratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f)) =
          ratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f) := kratTick_eq _ _ _ _
      cases fs with
      | nil =>
        show (kacc _ acc).map dz = _
        rw [kacc_dz, hr]; rfl
      | cons g gs =>
        rw [ih _ (List.cons_ne_nil _ _), kacc_dz, hr]
        show _ = Option.map _ (match hullList Wn Wd mn md hn hd Mn Md (g :: gs) with
          | some (lo, hi) => _ | none => none)
        cases hullList Wn Wd mn md hn hd Mn Md (g :: gs) with
        | none => rfl
        | some lh =>
          obtain ⟨lo, hi⟩ := lh
          cases acc with
          | none =>
            simp only [Option.map_some, Option.map_none, mergeO, Option.some.injEq, Prod.mk.injEq,
              and_true]
            exact min_comm _ _
          | some a =>
            simp only [Option.map_some, mergeO, Option.some.injEq, Prod.mk.injEq]
            constructor <;> simp only [min_def, max_def] <;> split_ifs <;> omega

theorem khull_eq (Wn Wd mn md hn hd Mn Md : ℕ) (l : List ℕ) :
    (khull Wn Wd mn md hn hd Mn Md l).map (fun q => (q.1.dec, q.2.dec)) =
      hullList Wn Wd mn md hn hd Mn Md l := by
  cases l with
  | nil => rfl
  | cons f fs =>
    have := khullS_spec Wn Wd mn md hn hd Mn Md (f :: fs) none (List.cons_ne_nil _ _)
    simp only [Option.map_none] at this
    show Option.map dz _ = _
    rw [khull, this]
    cases hullList Wn Wd mn md hn hd Mn Md (f :: fs) <;> rfl

theorem dec_znorm (a : Zp) : (znorm a).dec = a.dec := by
  simp only [znorm, Zp.dec, Nat.sub_eq]; omega

theorem kevalZ_dec (σ : ℕ → Zp) (e : Ck.E) : (kevalZ σ e).dec = e.evalZ (fun i => (σ i).dec) := by
  induction e with
  | var i => rfl
  | const c => exact dec_encZ c
  | add a b iha ihb =>
    show (znorm (zadd (kevalZ σ a) (kevalZ σ b))).dec = _
    rw [dec_znorm, dec_zadd, iha, ihb]; rfl
  | sub a b iha ihb =>
    show (znorm (zsub (kevalZ σ a) (kevalZ σ b))).dec = _
    rw [dec_znorm, dec_zsub, iha, ihb]; rfl
  | mul a b iha ihb =>
    show (znorm (zmul (kevalZ σ a) (kevalZ σ b))).dec = _
    rw [dec_znorm, dec_zmul, iha, ihb]; rfl

theorem kNumF_eq : kNumF = kNum := by
  funext f d C
  simp only [kNumF, kNum, ztoNat_eq', dec_zadd, kevalZ_dec, klog2_eq]
  congr 2

theorem kratioHull_eq (num den : FT) (d : ℕ) (C : Cone3) :
    (kratioHull num den d C).map IvP.dec = ratioHull num den d C := by
  unfold kratioHull ratioHull
  rw [kNumF_eq]
  obtain ⟨Wn, Mn⟩ := kNum num d C
  obtain ⟨Wd, Md⟩ := kNum den d C
  simp only []
  rw [kValidPos_eq, ← khull_eq]
  cases khull Wn Wd (2 ^ Wn - 1) (2 ^ Wd - 1) (2 ^ (Wn - 1)) (2 ^ (Wd - 1)) Mn Md (validPos d) <;> rfl

theorem kmapM_eq {α β γ : Type} (f : α → Option β) (g : α → Option γ) (d : β → γ)
    (h : ∀ a, (f a).map d = g a) (l : List α) : (kmapM f l).map (List.map d) = l.mapM g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.mapM_cons, ← h, ← ih]
    show Option.map _ (@Option.rec β (fun _ => Option (List β)) none _ (f a)) = _
    cases f a with
    | none => rfl
    | some b =>
      show Option.map _ (@Option.rec (List β) (fun _ => Option (List β)) none _ (kmapM f as)) = _
      cases kmapM f as <;> rfl

theorem krowD_eq : krowD = rowB := by
  funext C g
  obtain ⟨d, l⟩ := g
  cases l with
  | nil => rfl
  | cons den vals =>
    show (kmapM (fun v => kratioHull v den d C) vals).map (List.map IvP.dec) = _
    rw [kmapM_eq _ (fun v => ratioHull v den d C) IvP.dec (fun v => kratioHull_eq v den d C)]
    rfl

/-- **The fast box check is the box check.** -/
theorem NodeRec.boxOKF_eq : NodeRec.boxOKF = NodeRec.boxOK := by
  funext gs r
  unfold NodeRec.boxOKF NodeRec.boxOK
  rw [krowD_eq, boxAtR_rowB]

theorem kboxBody_eq (r0 r1 r2 r3 r4 r5 r6 r7 : Option (List IvP)) :
    (kboxBody r0 r1 r2 r3 r4 r5 r6 r7).map BoxP.dec =
      boxBody (r0.map (List.map IvP.dec)) (r1.map (List.map IvP.dec)) (r2.map (List.map IvP.dec))
        (r3.map (List.map IvP.dec)) (r4.map (List.map IvP.dec)) (r5.map (List.map IvP.dec))
        (r6.map (List.map IvP.dec)) (r7.map (List.map IvP.dec)) := by
  rcases r0 with _ | ⟨_ | ⟨sl, _ | ⟨_, _⟩⟩⟩ <;> try rfl
  rcases r1 with _ | ⟨_ | ⟨B0, _ | ⟨B1, _ | ⟨B2, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> try rfl
  rcases r2 with _ | ⟨_ | ⟨s0, _ | ⟨S, _ | ⟨s2, _ | ⟨e, _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨X, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try rfl
  rcases r3 with _ | ⟨_ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨p0, _ | ⟨p1, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> try rfl
  rcases r4 with _ | ⟨_ | ⟨L, _ | ⟨_, _⟩⟩⟩ <;> try rfl
  rcases r5 with _ | ⟨_ | ⟨h, _ | ⟨_, _⟩⟩⟩ <;> try rfl
  rcases r6 with _ | ⟨_ | ⟨u, _ | ⟨_, _⟩⟩⟩ <;> try rfl
  rcases r7 with _ | ⟨_ | ⟨a, _ | ⟨_, _⟩⟩⟩ <;> try rfl
  simp only [Option.map_some, List.map_cons, List.map_nil, kboxBody, boxBody]
  rw [show ∀ (c : Bool) (B : BoxP), Option.map BoxP.dec (bsel c (some B) none) =
    if c = true then some B.dec else none from fun c B => by cases c <;> rfl]
  have hT : kT.dec = srTick := rfl
  simp only [zpos_eq, zeq_eq, zlt_eq, dec_zneg, dec_zmin, band_eq, ← IvP.dec_lo, ← IvP.dec_hi,
    dec_isub, dec_imul, dec_isq, dec_ineg, dec_ipt, BoxP.dec, pt, hT, beq_eq_decide]
  rfl

theorem kboxAt_eq (gs : List (ℕ × List FT)) (C : Cone3) :
    (kboxAt gs C).map BoxP.dec = boxAtR krowD gs C := by
  rcases gs with _ | ⟨g0, _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | ⟨g4, _ | ⟨g5, _ | ⟨g6, _ | ⟨g7, _ | ⟨g8, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try rfl
  exact kboxBody_eq _ _ _ _ _ _ _ _

theorem NodeRec.boxOKG_eq : NodeRec.boxOKG = NodeRec.boxOK := by
  funext gs r
  unfold NodeRec.boxOKG NodeRec.boxOK
  rw [kboxAt_eq, krowD_eq, boxAtR_rowB]

theorem kivEq_eq (I : IvP) (J : SrIval) : kivEq I J = (I.dec == J) := by
  obtain ⟨lo, hi⟩ := J
  simp only [kivEq, band_eq, zeq_eq, dec_encZ, IvP.dec]
  rw [Bool.eq_iff_iff]; simp

theorem kboxEq_eq (B : BoxP) (X : Box) : kboxEq B X = (B.dec == X) := by
  cases X
  simp only [kboxEq, band_eq, kivEq_eq, BoxP.dec]
  rw [Bool.eq_iff_iff]; simp [Bool.and_assoc]

theorem NodeRec.boxOKH_eq : NodeRec.boxOKH = NodeRec.boxOK := by
  rw [← NodeRec.boxOKG_eq]
  funext gs r
  unfold NodeRec.boxOKH NodeRec.boxOKG
  cases kboxAt gs r.cone with
  | none => rfl
  | some B => show kboxEq B r.box = (some B.dec == some r.box); rw [kboxEq_eq]; rfl

end APSPResearch.Modular.Sr2Cap.CapK
