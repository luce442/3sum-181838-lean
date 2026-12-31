/- Modified for the Egret 3SUM transfer. Keeps the COP and spectral realization in
   Curve.Places. Replaces direct selection by the cap price proof. -/
/- OPT_12 direct Selection (ρ = 1, no Retune) for 3SUM (Z) < 1.81898960540. -/
/- Modified 2026-12-20 by Jerry Jiaheng Chen (@CubeJerry) with Google Antigravity
   for a 248 ppm row bias and tangent-ray repricing. See PROOF.md. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE.
   Modifications Copyright (c) 2026 Joseph Bebel, under the same license. -/
/- OPT_12 direct Selection (ρ = 1, no Retune) for 3SUM (Z) < 1.81898960540. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
/- Adapted from Submission/Egret/Bridge.lean in josephbebel/3sum-egret-transfer,
   dbba2b556222d784632faf652b020c89a65c78e5. This file uses the
   new contact-gradient variance estimate and the 90919/50000 tariff. -/
import Submission.MinPlusLocal.Domain38
import Submission.MinPlusLocal.Rate38
import Submission.Curve.COP
import Submission.Curve.Aim
import Submission.OAI.LinearAlgebra.SpectralBooks.GeodesicExtension
import Submission.OAI.LinearAlgebra.SpectralBooks.Curvature
import Submission.OAI.LinearAlgebra.SpectralBooks.Fermion.FermionExtract
import Submission.OAI.LinearAlgebra.SpectralBooks.Fermion.WickIdentity

noncomputable section
set_option autoImplicit false
open scoped Classical NNReal
namespace Boost.Curve
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks SiteTensor
open APSPResearch.Modular
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

/-- OAI's whole-segment CAT(0) gives the midpoint form. -/
private theorem midpoint38 {Y : Type} [MetricSpace Y] (h : CATZero Y) : IsCAT0 Y := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨γ, ⟨h0, h1, hd⟩, hcn⟩ := h x y
  have hI0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hIh : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨γ (1 / 2), ?_, ?_, fun z => ?_⟩
  · have := hd 0 hI0 (1 / 2) hIh
    rw [h0] at this
    rw [this]; norm_num [abs_of_neg]; ring
  · have := hd (1 / 2) hIh 1 hI1
    rw [h1] at this
    rw [this]; norm_num [abs_of_neg]; ring
  · have := hcn z (1 / 2) hIh
    linarith

private theorem scaled38 (φ : Character) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    let d := rawWireDistance φ r
    d 1 2 < 1 ∧ d 2 0 < 1 ∧ d 0 1 < 1 ∧
    ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      4 * (y*z*d 1 2 + z*x*d 2 0 + x*y*d 0 1) ≤ (x+y+z)^2 := by
  have e (s t : Fin 3) : rawWireDistance φ r s t = r * rawWireDistance φ 1 s t := by
    simp [rawWireDistance, rawLogPrice]
  have h (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      4 * (y*z*rawWireDistance φ r 1 2 + z*x*rawWireDistance φ r 2 0 + x*y*rawWireDistance φ r 0 1)
        ≤ r * (x+y+z)^2 := by
    rw [e,e 2,e 0]
    linarith only [mul_le_mul_of_nonneg_left (COP φ x y z hx hy hz) hr]
  refine ⟨?_,?_,?_,fun x y z hx hy hz => (h _ _ _ hx hy hz).trans (mul_le_of_le_one_left
    (sq_nonneg _) hr1.le)⟩
  · linarith only [h 0 1 1 le_rfl zero_le_one zero_le_one,hr1]
  · linarith only [h 1 0 1 zero_le_one le_rfl zero_le_one,hr1]
  · linarith only [h 1 1 0 zero_le_one zero_le_one le_rfl,hr1]

theorem placed38 : Aim38 := by
  intro φ r hr hr1
  obtain ⟨X,inst,P,p,complete,g,distp,hp⟩ :=
    SpectralPlacementPrices.realize_finite_point_geodesic φ r hr
  have paid (T : Raw.{0} (Fin 3) ℚ) : P.price T p = rawLogPrice φ r T := by
    have e := hp T id
    rw [Function.comp_id, rawLogPrice,ofRaw_eq_iff.mpr T.group_id_equivalent] at e
    exact e
  have dg := paid (Raw.diagonal (Fin 3) ℚ (Fin 2))
  have he := map_natCast (normalizedSpectrum.toRingHom φ) 2
  change φ.val (2 : TensorClass.{0} (Fin 3) ℚ) = 2 at he
  rw [P.price_binaryDiagonal_eq,rawLogPrice,ofRaw_diagonal_fin_eq_natCast] at dg
  have hdg : P.diagonal {p 0,p 1,p 2} = r := by
    simpa [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide,he,
      Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] using dg
  have hc := P.catZero_of_truncatedIdentity g
    (Fermion.truncatedIdentity_of_laurent Fermion.laurentCrossingIdentity)
  obtain ⟨h₀,h₁,h₂,cp⟩ := scaled38 φ hr hr1
  let _ := midpoint38 hc
  let Z : ZhouPlacement := {
    X := X
    A := p 0
    B := p 2
    C := p 1
    Q := P
    norm := by
      have perm : ({p 0, p 2, p 1} : Finset X) = {p 0, p 1, p 2} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [perm, hdg]
      exact hr1.le }
  obtain ⟨o,ho⟩ := MinPlus38.affordable Z
    (by change dist (p 0) (p 2) < 1; rw [dist_comm, distp]; exact h₁)
    (by change dist (p 0) (p 1) < 1; rw [distp]; exact h₂)
    (by
      intro x y z hx hy hz
      change 4 * (x*y*dist (p 0) (p 2) + x*z*dist (p 0) (p 1) + y*z*dist (p 2) (p 1)) ≤ _
      rw [dist_comm (p 0) (p 2), dist_comm (p 2) (p 1)]
      simp_rw [distp]
      linarith only [cp x z y hx hz hy])
  refine ⟨X,inst,P,p 0,p 1,p 2,o,?_,?_⟩
  · rw [show ![p 0,p 1,p 2] = p by funext i; fin_cases i <;> rfl]
    exact paid
  · simp only [zero_mul,zero_add]
    exact ho

end Boost.Curve

namespace MinPlus38

/-- All n+n-1 output positions, with the least minimizing left index
and the number of minimizing pairs, in the convolution contract. -/
theorem solved : MinPlusMemory.convolution.SolvedInTime (90919 / 50000) :=
  fromPrice Boost.Curve.placed38

/-- Deterministic word-RAM running-time statement. -/
theorem wordTime : MinPlusStatement.WordTime (90919 / 50000) :=
  wordTime_of_price Boost.Curve.placed38

end MinPlus38
end

#print axioms MinPlus38.Cert.domain_paid
#print axioms Boost.Curve.placed38
#print axioms MinPlus38.solved
#print axioms MinPlus38.wordTime
