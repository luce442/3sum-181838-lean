/-
  A time bound uniform in the input length, with a strict margin at rate r.
  Can itself accounts for the harmless polylogarithmic factors.
-/
import Submission.Boost.TensorLoop
import Submission.Boost.TensorTime
import Submission.Boost.Fast
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Boost
namespace MinPlusTime

def Upper (r : ℚ) (t : ℕ → ℕ) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ a < (r : ℝ) ∧ ∃ C : ℕ,
    ∀ n : ℕ, (t n : ℝ) ≤ C * ((n : ℝ)+2)^a

variable {r : ℚ} {t s : ℕ → ℕ}

theorem Upper.linear (hr : 1 < r) : Upper r (fun m => m+1) := by
  refine ⟨1,by norm_num,by exact_mod_cast hr,1,?_⟩
  intro n
  push_cast
  rw [Real.rpow_one,one_mul]
  linarith

theorem Upper.plus (h : Upper r t) (g : Upper r s) : Upper r (fun n => t n + s n) := by
  obtain ⟨a,ha,ar,A,ta⟩ := h
  obtain ⟨b,hb,br,B,sb⟩ := g
  refine ⟨max a b,ha.trans (le_max_left ..),max_lt ar br,A+B,?_⟩
  intro n
  have hn : (1 : ℝ) ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Nat.cast_add,Nat.cast_add,add_mul]
  exact add_le_add ((ta n).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn (le_max_left ..)) (by positivity)))
    ((sb n).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn (le_max_right ..)) (by positivity)))

variable {I : Type} {m : I → ℕ} {e f g : I → Val}

def Runs (r : ℚ) (m : I → ℕ) (e f : I → Val) : Prop :=
  ∃ t : ℕ → ℕ, (∀ n, n < t n) ∧ Upper r t ∧ Can m e (t ∘ m) f

theorem of_upper (hr : 1 < r) (h : Upper r t) (c : Can m e (t ∘ m) f) :
    Runs r m e f := by
  refine ⟨_,fun n => ?_,h.plus (Upper.linear hr),c.le (fun i => Nat.le_add_right _ _)⟩
  omega

theorem linear (hr : 1 < r) (c : Can m e m f) : Runs r m e f :=
  ⟨_,fun _ => Nat.lt_succ_self _,Upper.linear hr,c.le fun i => Nat.le_succ (m i)⟩

theorem Runs.serial (h : Runs r m e f) (k : Runs r m f g) : Runs r m e g := by
  obtain ⟨t,ht,ct,h⟩ := h
  obtain ⟨s,hs,cs,k⟩ := k
  exact ⟨_,fun n => (ht n).trans_le (Nat.le_add_right _ _),ct.plus cs,h.comp k⟩

theorem Runs.parallel (h : Runs r m e f) (k : Runs r m e g) :
    Runs r m e (fun i => .pair (f i) (g i)) := by
  obtain ⟨t,ht,ct,h⟩ := h
  obtain ⟨s,hs,cs,k⟩ := k
  exact ⟨_,fun n => (ht n).trans_le (Nat.le_add_right _ _),ct.plus cs,Can.pair h k⟩

theorem Runs.keep (h : Runs r m e f) : Runs r m e (fun i => .pair (e i) (f i)) := by
  obtain ⟨t,ht,ct,h⟩ := h
  exact ⟨t,ht,ct,Tensor.keep h⟩

theorem Runs.congr (h : Runs r m e f) (eq : ∀ i, f i = g i) : Runs r m e g := by
  obtain ⟨t,ht,ct,h⟩ := h
  exact ⟨t,ht,ct,h.congr eq⟩

theorem loop {len : I → ℕ} (fl : FastN m e len) (sl : Slow m len)
    (state : I → ℕ → Val) (init : Fast m e (fun i => state i 0))
    (body : Runs r (m ∘ Sigma.fst)
      (fun j : Idx len => .pair (ext e len j) (state j.1 j.2.val))
      (fun j => state j.1 (j.2.val+1))) :
    Runs r m e (fun i => state i (len i)) := by
  obtain ⟨t,ht,ct,b⟩ := body
  have pos : ∀ i, 0 < (t ∘ m) i := fun i => (Nat.zero_le _).trans_lt (ht (m i))
  have it := Can.iterBound sl.poly fl state init pos b
  exact ⟨t,ht,ct,it.mono (Within.mul sl)⟩

end MinPlusTime

#print axioms MinPlusTime.Upper.plus
#print axioms MinPlusTime.loop
