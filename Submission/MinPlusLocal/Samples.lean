import Submission.MinPlusLocal.Regions
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 5000
set_option Elab.async false
namespace MinPlus38.Cert

def sample (G : RangeI) (A : Slope) (P : Patch) (m : MatrixI) (x : Int) (b : Slice) : Bool :=
  decide (x ≤ b.stop ∧ -N ≤ b.t ∧ b.t ≤ N) &&
    pair G A P m 1 b.t x b.stop G.neg G.pos b.left &&
    pair G A P m (-1) (-b.t) x b.stop (-G.pos) (-G.neg) b.right

theorem add_sample {G : RangeI} {A : Slope} {P : Patch} {m : MatrixI}
    {y x : Int} {b : Slice} {bs : List Slice}
    (hs : sample G A P m x b = true)
    (ht : slices G A P m y b.stop bs = true) :
    slices G A P m y x (b::bs) = true := by
  change (sample G A P m x b && slices G A P m y b.stop bs) = true
  rw [hs,ht]; rfl

theorem slab_ok {s : Slab} {G : RangeI} {P : Patch} {i j : Bool}
    (hb : s.basic G P i j = true)
    (hs : slices G s.ang P (P.mat i j) s.hi s.lo s.body = true) :
    s.pass G P i j = true := by
  unfold Slab.pass; rw [hb,hs]; rfl

theorem region_ok {r : Region} (hg : r.g.valid = true) (hp : r.p.valid = true)
    (b : r.mid.pass r.g r.p false false = true) (c : r.left.pass r.g r.p true false = true)
    (d : r.right.pass r.g r.p false true = true) (e : r.both.pass r.g r.p true true = true) :
    r.pass = true := by
  unfold Region.pass; rw [hg,hp,b,c,d,e]; rfl

end MinPlus38.Cert
