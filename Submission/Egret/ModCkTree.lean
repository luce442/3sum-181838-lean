/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModCkTree of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModCkKron
import Submission.Egret.ModCkForms
set_option maxHeartbeats 1800000

/-!
# ModCk: leaf test, bisection tree and soundness for `PriceTestOK`

A certificate is a binary tree. A node `split a b` replaces the cone `V` by the two cones
`child V a b` (vertex `b` becomes `V_a + V_b`, the others are doubled) and `child V b a`.
A leaf of kind `0` is accepted when the dense form has nonnegative coefficients on the cone; a leaf of
kind `n+1` when the form `J` and the form of mass vector `n` do.  The coefficient test is the Kronecker
digit test of `ModCkKron`.
-/

namespace APSPResearch
namespace Modular
namespace Ck

open MvPolynomial

/-- Cone vertices `V v k` (vertex `v`, coordinate `k`), natural numbers. -/
abbrev Cone := ℕ → ℕ → ℕ

def Cone.root : Cone := fun v k => if v = k then 1 else 0

def Cone.child (V : Cone) (x y : ℕ) : Cone :=
  fun v k => if v = y then V y k + V x k else 2 * V v k

/-- Kernel test: every coefficient of `e(V^T u)` is `≥ 0`. -/
def leafOK (e : E) (V : Cone) : Bool :=
  match e.hdeg with
  | none => false
  | some d =>
    decide (d ≤ 12) &&
    (let bd := e.bnd (fun k => V 0 k + V 1 k + V 2 k)
     let W := Nat.log2 bd + 2
     let xs : ℕ → ℤ := fun k => (V 0 k : ℤ) * 2 ^ (13 * W) + (V 1 k : ℤ) * 2 ^ W + (V 2 k : ℤ)
     (e.evalZ xs + (biasN W 169 : ℤ)).toNat &&& biasN W 169 == biasN W 169)

/-- `z_k = Σ_v u_v V_{v k}`. -/
def zr (u : ℕ → ℝ) (V : Cone) (k : ℕ) : ℝ := u 0 * V 0 k + u 1 * V 1 k + u 2 * V 2 k

noncomputable def sig (V : Cone) (k : ℕ) : P3 :=
  C (V 0 k : ℤ) * X 0 + C (V 1 k : ℤ) * X 1 + C (V 2 k : ℤ) * X 2

theorem eval_ringHom {R : Type*} [CommRing R] (φ : P3 →+* R) (σ : ℕ → P3) (e : E) :
    φ (e.eval σ) = e.eval (fun k => φ (σ k)) := by
  induction e <;> simp_all [E.eval]

theorem sig_homog (V : Cone) (k : ℕ) : (sig V k).IsHomogeneous 1 := by
  unfold sig
  have h : ∀ (c : ℤ) (i : Fin 3), (C c * X i : P3).IsHomogeneous 1 := by
    intro c i
    have := (isHomogeneous_C (σ := Fin 3) (R := ℤ) c).mul (isHomogeneous_X ℤ i)
    simpa using this
  exact ((h _ 0).add (h _ 1)).add (h _ 2)

theorem l1_C_mul_X_le (c : ℤ) (i : Fin 3) : l1 (C c * X i : P3) ≤ c.natAbs := by
  have : (C c * X i : P3) = monomial (Finsupp.single i 1) c := by
    rw [X, C_mul_monomial]; simp
  rw [this]; exact l1_monomial_le _ _

theorem l1_sig_le (V : Cone) (k : ℕ) : l1 (sig V k) ≤ V 0 k + V 1 k + V 2 k := by
  unfold sig
  refine (l1_add_le _ _).trans (Nat.add_le_add ((l1_add_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
  · simpa using l1_C_mul_X_le (V 0 k : ℤ) 0
  · simpa using l1_C_mul_X_le (V 1 k : ℤ) 1
  · simpa using l1_C_mul_X_le (V 2 k : ℤ) 2

theorem nonneg_eval (G : P3) (hG : ∀ α, 0 ≤ G.coeff α) (u : Fin 3 → ℝ) (hu : ∀ i, 0 ≤ u i) :
    0 ≤ aeval u G := by
  rw [aeval_def, eval₂_eq']
  apply Finset.sum_nonneg; intro α _
  apply mul_nonneg
  · simpa using (show (0 : ℝ) ≤ ((G.coeff α : ℤ) : ℝ) by exact_mod_cast hG α)
  · exact Finset.prod_nonneg (fun i _ => pow_nonneg (hu i) _)

theorem leafOK_sound (e : E) (V : Cone) (h : leafOK e V = true) (u : ℕ → ℝ)
    (hu : ∀ i, 0 ≤ u i) : 0 ≤ e.eval (zr u V) := by
  unfold leafOK at h
  rcases hd : e.hdeg with _ | d
  · simp [hd] at h
  rw [hd] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hd12, htest⟩ := h
  set bd := e.bnd (fun k => V 0 k + V 1 k + V 2 k) with hbd
  set W := Nat.log2 bd + 2 with hW
  have hl : l1 (e.eval (sig V)) < 2 ^ (W - 1) := by
    have h1 := eval_l1_le (sig V) (fun k => V 0 k + V 1 k + V 2 k) (l1_sig_le V) e
    have h2 : bd < 2 ^ (Nat.log2 bd + 1) := Nat.lt_log2_self
    have : W - 1 = Nat.log2 bd + 1 := by omega
    rw [this]; exact lt_of_le_of_lt h1 h2
  have hG := eval_homog (sig V) (sig_homog V) e d hd
  have hkron : (eval (kpt W) (e.eval (sig V))) =
      e.evalZ (fun k => (V 0 k : ℤ) * 2 ^ (13 * W) + (V 1 k : ℤ) * 2 ^ W + (V 2 k : ℤ)) := by
    rw [eval_ringHom (eval (kpt W)) (sig V) e, E.eval_int]
    congr 1
    funext k
    simp [sig, kpt]
  have hcoef := leaf_coeff_nonneg W d (by omega) hd12 _ hG hl (by rw [hkron]; exact htest)
  have hu3 : ∀ i : Fin 3, 0 ≤ (fun j : Fin 3 => u j) i := fun i => hu i
  have hnn := nonneg_eval _ hcoef (fun j : Fin 3 => u j) hu3
  have hmap := eval_ringHom (aeval (fun j : Fin 3 => u j)).toRingHom (sig V) e
  have : ∀ k, (aeval (fun j : Fin 3 => u j)) (sig V k) = zr u V k := by
    intro k; simp [sig, zr]; ring
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, this] at hmap
  rw [← hmap]; exact hnn

end Ck
end Modular
end APSPResearch
