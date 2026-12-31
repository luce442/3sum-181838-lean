/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModCkForms of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModCkE
import Submission.Egret.ModPrice
set_option maxHeartbeats 1800000

/-!
# ModCk: the forms of `verify.py` as expression trees, and their link to `ModPrice`

All constants are integers (the parameters scaled by a common denominator `den`); a mass vector is an
integer triple `a` (real masses `a_i / da`).  `Par.Matches a den` says the integers are `den` times
the rational data of the axes `a`.
-/

namespace APSPResearch
namespace Modular
namespace Ck

open E

def z (i : ℕ) : E := var i
def Zs : E := add (add (z 0) (z 1)) (z 2)
def delta : E := mul (mul (sub Zs (z 0)) (sub Zs (z 1))) (sub Zs (z 2))
def S (i : ℕ) : E := mul (mul (z i) (sub Zs (z i))) Zs
def e2 : E := mul (mul (mul (const 2) (z 0)) (z 1)) (z 2)
def T (i : ℕ) : E := sub (mul (const 2) (S i)) e2
def Rr (j k : ℕ) : E := sub (mul (add (z j) (z k)) Zs) (mul (z j) (z k))
def r3 : E := mul (mul (Rr 1 2) (Rr 2 0)) (Rr 0 1)
def sq (x : E) : E := mul x x

/-- Integer data of one price test: parameters scaled by `den` (`c = den`). -/
structure Par where
  price : ℤ
  c : ℤ
  w : ℤ
  l : ℤ
  t : ℤ
  p : ℤ
  q : ℤ

def denseE (P : Par) : E :=
  sub (mul (const P.price) delta)
    (add (add (mul (const P.c) (S 0)) (mul (const P.w) (S 1))) (mul (const P.l) (S 2)))

def jE (P : Par) : E :=
  sub (mul (const P.price) delta)
    (add (add (mul (const P.c) (S 0)) (mul (const (P.w - P.p)) (S 1)))
      (mul (const (P.l - P.q)) (S 2)))

def pairE (i : ℕ) : E := mul r3 (add (sq (T i)) (sq e2))
def rI : ℕ → E
  | 0 => Rr 1 2
  | 1 => Rr 2 0
  | _ => Rr 0 1
def diagE (j k : ℕ) : E :=
  mul (mul (mul (mul (z j) (z k)) (mul (T j) (T k))) (rI j)) (rI k)

def massE (P : Par) (a0 a1 a2 : ℤ) : E :=
  sub (mul (const ((a0 + a1 + a2) * (a0 * a1 * a2))) (mul (mul (const 4) r3) (sq (jE P))))
    (mul (const (P.t ^ 2 * (a1 * a2) + P.q ^ 2 * (a2 * a0) + P.p ^ 2 * (a0 * a1)))
      (add (add (add (add (add
        (mul (const (a1 * a2)) (pairE 0))
        (mul (const (a2 * a0)) (pairE 1)))
        (mul (const (a0 * a1)) (pairE 2)))
        (mul (const (a0 ^ 2)) (diagE 1 2)))
        (mul (const (a1 ^ 2)) (diagE 2 0)))
        (mul (const (a2 ^ 2)) (diagE 0 1))))

theorem hdeg_denseE (P : Par) : (denseE P).hdeg = some 3 := by
  simp [denseE, delta, S, Zs, z, hdeg]

theorem hdeg_jE (P : Par) : (jE P).hdeg = some 3 := by
  simp [jE, delta, S, Zs, z, hdeg]

theorem hdeg_massE (P : Par) (a0 a1 a2 : ℤ) : (massE P a0 a1 a2).hdeg = some 12 := by
  simp [massE, jE, pairE, diagE, rI, r3, Rr, sq, T, e2, delta, S, Zs, z, hdeg]

/-- The integers are `den` times the rational data of `a`. -/
structure Par.Matches (P : Par) (a : IncAxes) (den : ℤ) : Prop where
  price : (P.price : ℚ) = den * a.price
  c : (P.c : ℚ) = den
  w : (P.w : ℚ) = den * a.w
  l : (P.l : ℚ) = den * a.l
  t : (P.t : ℚ) = den * a.t
  p : (P.p : ℚ) = den * a.p
  q : (P.q : ℚ) = den * a.q

def zv (z0 z1 z2 : ℝ) : ℕ → ℝ
  | 0 => z0
  | 1 => z1
  | _ => z2

theorem denseE_real {P : Par} {a : IncAxes} {den : ℤ} (hm : P.Matches a den) (σ : ℕ → ℝ) :
    (denseE P).eval σ = den * fDense (σ 0) (σ 1) (σ 2) a := by
  have h1 : (P.price : ℝ) = den * a.price := by exact_mod_cast hm.price
  have h2 : (P.c : ℝ) = den := by exact_mod_cast hm.c
  have h3 : (P.w : ℝ) = den * a.w := by exact_mod_cast hm.w
  have h4 : (P.l : ℝ) = den * a.l := by exact_mod_cast hm.l
  simp only [denseE, delta, S, Zs, z, E.eval, fDense, fDelta, fS, fZ]
  rw [h1, h2, h3, h4]; ring

theorem jE_real {P : Par} {a : IncAxes} {den : ℤ} (hm : P.Matches a den) (σ : ℕ → ℝ) :
    (jE P).eval σ = den * fJ (σ 0) (σ 1) (σ 2) a := by
  have h1 : (P.price : ℝ) = den * a.price := by exact_mod_cast hm.price
  have h2 : (P.c : ℝ) = den := by exact_mod_cast hm.c
  have h3 : (P.w : ℝ) = den * a.w := by exact_mod_cast hm.w
  have h4 : (P.l : ℝ) = den * a.l := by exact_mod_cast hm.l
  have h5 : (P.p : ℝ) = den * a.p := by exact_mod_cast hm.p
  have h6 : (P.q : ℝ) = den * a.q := by exact_mod_cast hm.q
  simp only [jE, delta, S, Zs, z, E.eval, fJ, fDelta, fS, fZ, Int.cast_sub]
  rw [h1, h2, h3, h4, h5, h6]; ring

theorem massE_real {P : Par} {a : IncAxes} {den : ℤ} (hm : P.Matches a den) (hden : (den : ℝ) ≠ 0)
    (a0 a1 a2 : ℤ) (da : ℝ) (hda : da ≠ 0) (σ : ℕ → ℝ) :
    (massE P a0 a1 a2).eval σ =
      den ^ 2 * da ^ 4 * fMass (σ 0) (σ 1) (σ 2) a (a0 / da) (a1 / da) (a2 / da) := by
  have h1 : (a.price : ℝ) = P.price / den := by
    have : (P.price : ℝ) = den * a.price := by exact_mod_cast hm.price
    field_simp; linarith
  have h3 : (a.w : ℝ) = P.w / den := by
    have : (P.w : ℝ) = den * a.w := by exact_mod_cast hm.w
    field_simp; linarith
  have h4 : (a.l : ℝ) = P.l / den := by
    have : (P.l : ℝ) = den * a.l := by exact_mod_cast hm.l
    field_simp; linarith
  have h5 : (a.p : ℝ) = P.p / den := by
    have : (P.p : ℝ) = den * a.p := by exact_mod_cast hm.p
    field_simp; linarith
  have h6 : (a.q : ℝ) = P.q / den := by
    have : (P.q : ℝ) = den * a.q := by exact_mod_cast hm.q
    field_simp; linarith
  have h7 : (a.t : ℝ) = P.t / den := by
    have : (P.t : ℝ) = den * a.t := by exact_mod_cast hm.t
    field_simp; linarith
  have h2 : (P.c : ℝ) = den := by exact_mod_cast hm.c
  simp only [massE, jE, pairE, diagE, rI, r3, Rr, sq, T, e2, delta, S, Zs, z, E.eval,
    fMass, fJ, fR3, fR, fT, fE, fS, fZ, fDelta, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat]
  rw [h1, h3, h4, h5, h6, h7, h2]
  field_simp

end Ck
end Modular
end APSPResearch
