/- Copyright (c) 2026 Joseph Bebel. Apache-2.0; see LICENSE and NOTICE.
   Adapted for 3SUM from module ModSr2CapIvADual of the Egret APSP proof (verifier PR #444). -/
import Submission.Egret.ModSr2CapIvABase
set_option maxHeartbeats 1800000

/-!
# the cap checker interval soundness, part A: `dual` (ModSr2CapIvADual)

Soundness of the `dual p credit lo hi W s` (ModSr2CapMove §4) in real geometry
(cap.md §6). Real data enclosed by the path `p`:

* `B, hd, pd` in `p.box.B, p.box.hd, p.box.pd`, `base` in `p.base`, `sl` in `p.slope`;
* `Cr` in `p.box.C` with `0 ≤ Cr`, `hr` in `p.box.h`, `cr` in `credit`;
* the vertex data `vs : List (ℝ × ℝ × ℝ)` of `(A, Z, T)` enclosed by `p.verts`;
* the subinterval ends `vlo ∈ lo`, `vhi ∈ hi`.

The weights are `N(v) = base + v (hd + sign·sl·pd)` (`sr2IvA_N`, Python `weights`), the tilt is
`θ = theta/10⁹`, `w = B + θ hd`, and the cost is `sr2Tstar Cr θ hr cr vs v` (ModSr2CapSound6).

* `sr2IvA_dual_wpos`: `w > 0`.
* `sr2IvA_dual_direct`: a direct spec excludes every `v ∈ [vlo, vhi]` and `y ≥ 0` with
  `M(N(v)) y ≥ b(N(v))` and `w·y ≤ T*(v)` (needs `N(vlo), N(vhi) > 0`).
* `sr2IvA_dual_inter`: an interchanged spec excludes `ȳ ≥ 0` with `M(w) ȳ ≥ b(w)` and
  `N(v)·ȳ ≤ T*(v)`.
* `sr2IvA_dual_sound`: either spec, given both alternatives (`y` and `ȳ`).
-/

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvADual

/-- The real weights `N(v)` of Python `AffinePath.weights`. -/
def sr2IvA_N (base hd pd : Fin 3 → ℝ) (sign : ℤ) (sl v : ℝ) : Fin 3 → ℝ :=
  fun i => base i + v * (hd i + (sign : ℝ) * sl * pd i)

/-- The real vertex data of a path: `(A, Z, T)` enclosed by `Vert`. -/
def sr2IvA_vertMem (x : Vert) (r : ℝ × ℝ × ℝ) : Prop :=
  x.A.mem r.1 ∧ x.Z.mem r.2.1 ∧ x.T.mem r.2.2

theorem sr2IvA_weights_mem {baseI hdI pdI : V3} {sign : ℤ} {slI vI : SrIval}
    {base hd pd : Fin 3 → ℝ} {sl v : ℝ} (hb : sr2DSmem baseI base) (hh : sr2DSmem hdI hd)
    (hp : sr2DSmem pdI pd) (hsl : slI.mem sl) (hv : vI.mem v) :
    sr2DSmem (weightsOf baseI hdI pdI sign slI vI) (sr2IvA_N base hd pd sign sl v) := by
  have hk := mem_mulInt (n := sign) hsl
  obtain ⟨b0, b1, b2⟩ := hb
  obtain ⟨h0, h1, h2⟩ := hh
  obtain ⟨p0, p1, p2⟩ := hp
  exact ⟨mem_add b0 (mem_mul hv (mem_add h0 (mem_mul hk p0))),
    mem_add b1 (mem_mul hv (mem_add h1 (mem_mul hk p1))),
    mem_add b2 (mem_mul hv (mem_add h2 (mem_mul hk p2)))⟩

/-- The cost interval bounds the real tilted cost `T*`. -/
theorem sr2IvA_cost_hi {p : Path} {credit vI thI : SrIval} {Cr hr cr v θ : ℝ}
    {vs : List (ℝ × ℝ × ℝ)} (hC : p.box.C.mem Cr) (hC0 : 0 ≤ Cr) (hh : p.box.h.mem hr)
    (hcr : credit.mem cr) (hvs : List.Forall₂ sr2IvA_vertMem p.verts vs) (hv : vI.mem v)
    (hth : thI.mem θ) :
    sr2Tstar Cr θ hr cr vs v * srTick ≤ ((sub (p.cost vI thI) credit).hi : ℝ) := by
  have hT := sr2IvA_T
  set Is := p.verts.map fun x => add (add x.A (mul vI x.Z)) (mul thI x.T) with hIs
  set xs := vs.map fun x => x.1 + v * x.2.1 + θ * x.2.2 with hxs
  have hF : List.Forall₂ (fun I x => SrIval.mem I x) Is xs := by
    rw [hIs, hxs, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine hvs.imp ?_
    intro x r ⟨hA, hZ, hT'⟩
    exact mem_add (mem_add hA (mem_mul hv hZ)) (mem_mul hth hT')
  have hpm := sr2IvA_posMaxL hF
  set m := (posMaxL Is).lo with hm
  have hmem : (posMaxL Is).mem ((m : ℝ) / srTick) := sr2IvA_mem_pt _
  have h1 := mem_mul hC hmem
  have h2 := mem_mul (mem_mul hth hh) hv
  have h3 := mem_sub h1 h2
  have h4 := mem_sub h3 hcr
  have hxle : xs.foldr max 0 ≤ (m : ℝ) / srTick := by
    rw [le_div_iff₀ hT]; exact hpm
  have hk : Cr * xs.foldr max 0 ≤ Cr * ((m : ℝ) / srTick) := mul_le_mul_of_nonneg_left hxle hC0
  have e : sr2Tstar Cr θ hr cr vs v = Cr * xs.foldr max 0 - θ * hr * v - cr := by
    simp [sr2Tstar, hxs]
  unfold Path.cost
  rw [e]
  have := h4.2
  nlinarith

theorem sr2IvA_seg {a b v : ℝ} (h0 : a ≤ v) (h1 : v ≤ b) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ v = (1 - l) * a + l * b := by
  rcases eq_or_lt_of_le (h0.trans h1) with h | h
  · exact ⟨0, le_rfl, zero_le_one, by subst h; linarith⟩
  · refine ⟨(v - a) / (b - a), div_nonneg (by linarith) (by linarith), ?_, ?_⟩
    · rw [div_le_one (by linarith)]; linarith
    · field_simp; ring

theorem sr2IvA_N_mix (base hd pd : Fin 3 → ℝ) (sign : ℤ) (sl a b l : ℝ) :
    sr2IvA_N base hd pd sign sl ((1 - l) * a + l * b) =
      sr2Mix l (sr2IvA_N base hd pd sign sl a) (sr2IvA_N base hd pd sign sl b) := by
  funext i; simp only [sr2IvA_N, sr2Mix]; ring

theorem sr2IvA_theta_mem (th : ℤ) : (ofQ th unitZ).mem ((th : ℝ) / unitZ) :=
  sr2IvA_mem_ofQ (by decide)

/-- `dual` checks `w = B + θ hd > 0`. -/
theorem sr2IvA_dual_wpos {p : Path} {credit lo hi : SrIval} {WI : V3} {s : Spec}
    (hd : dual p credit lo hi WI s = true) {B hdr : Fin 3 → ℝ}
    (hB : sr2DSmem p.box.B B) (hhd : sr2DSmem p.box.hd hdr) :
    ∀ i, 0 < B i + (s.theta : ℝ) / unitZ * hdr i := by
  unfold dual at hd
  simp only [Bool.and_eq_true] at hd
  obtain ⟨hy, -⟩ := hd
  simp only [V3.allPos, Bool.and_eq_true, decide_eq_true_eq] at hy
  obtain ⟨⟨y0, y1⟩, y2⟩ := hy
  have ht := sr2IvA_theta_mem s.theta
  obtain ⟨B0, B1, B2⟩ := hB
  obtain ⟨h0, h1, h2⟩ := hhd
  intro i
  fin_cases i
  · exact sr2IvA_pos (mem_add B0 (mem_mul ht h0)) y0
  · exact sr2IvA_pos (mem_add B1 (mem_mul ht h1)) y1
  · exact sr2IvA_pos (mem_add B2 (mem_mul ht h2)) y2

private theorem sr2IvA_y_lo {p : Path} {θI : SrIval} {B hdr : Fin 3 → ℝ} {θ : ℝ}
    (hB : sr2DSmem p.box.B B) (hhd : sr2DSmem p.box.hd hdr) (ht : θI.mem θ) :
    sr2DSmem (⟨add p.box.B0 (mul θI p.box.hd0), add p.box.B1 (mul θI p.box.hd1),
      add p.box.B2 (mul θI p.box.hd2)⟩ : V3) (fun i => B i + θ * hdr i) := by
  obtain ⟨B0, B1, B2⟩ := hB
  obtain ⟨h0, h1, h2⟩ := hhd
  exact ⟨mem_add B0 (mem_mul ht h0), mem_add B1 (mem_mul ht h1), mem_add B2 (mem_mul ht h2)⟩

private theorem sr2IvA_lo_of_mem {I : V3} {x : Fin 3 → ℝ} (h : sr2DSmem I x) :
    (I.i0.lo : ℝ) ≤ x 0 * srTick ∧ (I.i1.lo : ℝ) ≤ x 1 * srTick ∧ (I.i2.lo : ℝ) ≤ x 2 * srTick :=
  ⟨h.1.1, h.2.1.1, h.2.2.1⟩

/-- **`dual`, direct spec** (cap.md §6, `(a, b) = (N, w)`). -/
theorem sr2IvA_dual_direct {p : Path} {credit lo hi : SrIval} {WI : V3} {th v0 v1 v2 : ℤ}
    (hd : dual p credit lo hi WI (.direct th v0 v1 v2) = true)
    {W B hdr pdr base : Fin 3 → ℝ} {Cr hr cr sl vlo vhi : ℝ} {vs : List (ℝ × ℝ × ℝ)}
    (hW : sr2DSmem WI W) (hB : sr2DSmem p.box.B B) (hhd : sr2DSmem p.box.hd hdr)
    (hpd : sr2DSmem p.box.pd pdr) (hbase : sr2DSmem p.base base) (hsl : p.slope.mem sl)
    (hC : p.box.C.mem Cr) (hC0 : 0 ≤ Cr) (hh : p.box.h.mem hr) (hcr : credit.mem cr)
    (hvs : List.Forall₂ sr2IvA_vertMem p.verts vs) (hlo : lo.mem vlo) (hhi : hi.mem vhi)
    (hN0 : ∀ i, 0 < sr2IvA_N base hdr pdr p.sign sl vlo i)
    (hN1 : ∀ i, 0 < sr2IvA_N base hdr pdr p.sign sl vhi i)
    {v : ℝ} (hv0 : vlo ≤ v) (hv1 : v ≤ vhi) {y : Fin 3 → ℝ} (hy : ∀ c, 0 ≤ y c)
    (hMy : ∀ r, sr2b W (sr2IvA_N base hdr pdr p.sign sl v) r ≤
      ∑ c, sr2M W (sr2IvA_N base hdr pdr p.sign sl v) r c * y c)
    (hwy : ∑ c, (B c + (th : ℝ) / unitZ * hdr c) * y c ≤
      sr2Tstar Cr ((th : ℝ) / unitZ) hr cr vs v) : False := by
  have ht := sr2IvA_theta_mem th
  unfold dual at hd
  simp only [Spec.theta, Bool.and_eq_true] at hd
  obtain ⟨-, hlo', hhi'⟩ := hd
  cases hMl : planes (p.weights lo) WI with
  | none => simp [hMl] at hlo'
  | some Ml =>
  cases hMh : planes (p.weights hi) WI with
  | none => simp [hMh] at hhi'
  | some Mh =>
  simp only [hMl, hMh] at hlo' hhi'
  have hwlo := sr2IvA_lo_of_mem (sr2IvA_y_lo hB hhd ht)
  have hNl := sr2IvA_weights_mem (sign := p.sign) hbase hhd hpd hsl hlo
  have hNh := sr2IvA_weights_mem (sign := p.sign) hbase hhd hpd hsl hhi
  have hTl := sr2IvA_cost_hi hC hC0 hh hcr hvs hlo ht
  have hTh := sr2IvA_cost_hi hC hC0 hh hcr hvs hhi ht
  obtain ⟨hu, hcol0, hval0⟩ := sr2DS_valid_sound (w := fun i => B i + (th : ℝ) / unitZ * hdr i)
    hNl hW hwlo hTl hMl hlo'
  obtain ⟨-, hcol1, hval1⟩ := sr2DS_valid_sound (w := fun i => B i + (th : ℝ) / unitZ * hdr i)
    hNh hW hwlo hTh hMh hhi'
  obtain ⟨l, hl0, hl1, hvl⟩ := sr2IvA_seg hv0 hv1
  have hconv := sr2Tstar_convex Cr ((th : ℝ) / unitZ) hr cr vs hC0 vlo vhi l hl0 hl1
  rw [← hvl] at hconv
  rw [hvl, sr2IvA_N_mix] at hMy
  exact sr2Dual_direct W _ _ (fun i => B i + (th : ℝ) / unitZ * hdr i) _ y _ _ _ l hN0 hN1
    hl0 hl1 hu hcol0 hcol1 hval0 hval1 hconv hy hMy hwy

/-- **`dual`, interchanged spec** (cap.md §6, `(a, b) = (w, N)`). -/
theorem sr2IvA_dual_inter {p : Path} {credit lo hi : SrIval} {WI : V3}
    {th u0 u1 u2 w0 w1 w2 : ℤ}
    (hd : dual p credit lo hi WI (.inter th u0 u1 u2 w0 w1 w2) = true)
    {W B hdr pdr base : Fin 3 → ℝ} {Cr hr cr sl vlo vhi : ℝ} {vs : List (ℝ × ℝ × ℝ)}
    (hW : sr2DSmem WI W) (hB : sr2DSmem p.box.B B) (hhd : sr2DSmem p.box.hd hdr)
    (hpd : sr2DSmem p.box.pd pdr) (hbase : sr2DSmem p.base base) (hsl : p.slope.mem sl)
    (hC : p.box.C.mem Cr) (hC0 : 0 ≤ Cr) (hh : p.box.h.mem hr) (hcr : credit.mem cr)
    (hvs : List.Forall₂ sr2IvA_vertMem p.verts vs) (hlo : lo.mem vlo) (hhi : hi.mem vhi)
    {v : ℝ} (hv0 : vlo ≤ v) (hv1 : v ≤ vhi) {y : Fin 3 → ℝ} (hy : ∀ c, 0 ≤ y c)
    (hMy : ∀ r, sr2b W (fun i => B i + (th : ℝ) / unitZ * hdr i) r ≤
      ∑ c, sr2M W (fun i => B i + (th : ℝ) / unitZ * hdr i) r c * y c)
    (hNy : ∑ c, sr2IvA_N base hdr pdr p.sign sl v c * y c ≤
      sr2Tstar Cr ((th : ℝ) / unitZ) hr cr vs v) : False := by
  have ht := sr2IvA_theta_mem th
  unfold dual at hd
  simp only [Spec.theta, Bool.and_eq_true] at hd
  obtain ⟨-, hrest⟩ := hd
  cases hM : planes (⟨add p.box.B0 (mul (ofQ th unitZ) p.box.hd0),
      add p.box.B1 (mul (ofQ th unitZ) p.box.hd1),
      add p.box.B2 (mul (ofQ th unitZ) p.box.hd2)⟩ : V3) WI with
  | none => simp [hM] at hrest
  | some M =>
  simp only [hM, Bool.and_eq_true] at hrest
  obtain ⟨hlo', hhi'⟩ := hrest
  have hwm := sr2IvA_y_lo hB hhd ht
  have hNl := sr2IvA_weights_mem (sign := p.sign) hbase hhd hpd hsl hlo
  have hNh := sr2IvA_weights_mem (sign := p.sign) hbase hhd hpd hsl hhi
  have hTl := sr2IvA_cost_hi hC hC0 hh hcr hvs hlo ht
  have hTh := sr2IvA_cost_hi hC hC0 hh hcr hvs hhi ht
  obtain ⟨hu0, hcol0, hval0⟩ := sr2DS_valid_sound hwm hW (sr2IvA_lo_of_mem hNl) hTl hM hlo'
  obtain ⟨hu1, hcol1, hval1⟩ := sr2DS_valid_sound hwm hW (sr2IvA_lo_of_mem hNh) hTh hM hhi'
  obtain ⟨l, hl0, hl1, hvl⟩ := sr2IvA_seg hv0 hv1
  have hconv := sr2Tstar_convex Cr ((th : ℝ) / unitZ) hr cr vs hC0 vlo vhi l hl0 hl1
  rw [hvl, sr2IvA_N_mix] at hNy
  exact sr2Dual_inter W _ _ _ _ _ y _ _ _ l hl0 hl1 hu0 hu1 hcol0 hcol1 hval0 hval1 hconv hy
    hMy hNy

/-- **`dual`, either spec**: given both alternatives of cap.md §6 at `v` (the direct one with
`y`, the interchanged one with the recentered `ȳ`), `dual = true` is a contradiction. -/
theorem sr2IvA_dual_sound {p : Path} {credit lo hi : SrIval} {WI : V3} {s : Spec}
    (hd : dual p credit lo hi WI s = true)
    {W B hdr pdr base : Fin 3 → ℝ} {Cr hr cr sl vlo vhi : ℝ} {vs : List (ℝ × ℝ × ℝ)}
    (hW : sr2DSmem WI W) (hB : sr2DSmem p.box.B B) (hhd : sr2DSmem p.box.hd hdr)
    (hpd : sr2DSmem p.box.pd pdr) (hbase : sr2DSmem p.base base) (hsl : p.slope.mem sl)
    (hC : p.box.C.mem Cr) (hC0 : 0 ≤ Cr) (hh : p.box.h.mem hr) (hcr : credit.mem cr)
    (hvs : List.Forall₂ sr2IvA_vertMem p.verts vs) (hlo : lo.mem vlo) (hhi : hi.mem vhi)
    (hN0 : ∀ i, 0 < sr2IvA_N base hdr pdr p.sign sl vlo i)
    (hN1 : ∀ i, 0 < sr2IvA_N base hdr pdr p.sign sl vhi i)
    {v : ℝ} (hv0 : vlo ≤ v) (hv1 : v ≤ vhi) {y yb : Fin 3 → ℝ}
    (hy : ∀ c, 0 ≤ y c)
    (hMy : ∀ r, sr2b W (sr2IvA_N base hdr pdr p.sign sl v) r ≤
      ∑ c, sr2M W (sr2IvA_N base hdr pdr p.sign sl v) r c * y c)
    (hwy : ∑ c, (B c + (s.theta : ℝ) / unitZ * hdr c) * y c ≤
      sr2Tstar Cr ((s.theta : ℝ) / unitZ) hr cr vs v)
    (hyb : ∀ c, 0 ≤ yb c)
    (hMyb : ∀ r, sr2b W (fun i => B i + (s.theta : ℝ) / unitZ * hdr i) r ≤
      ∑ c, sr2M W (fun i => B i + (s.theta : ℝ) / unitZ * hdr i) r c * yb c)
    (hNyb : ∑ c, sr2IvA_N base hdr pdr p.sign sl v c * yb c ≤
      sr2Tstar Cr ((s.theta : ℝ) / unitZ) hr cr vs v) : False := by
  cases s with
  | direct th v0 v1 v2 =>
    exact sr2IvA_dual_direct hd hW hB hhd hpd hbase hsl hC hC0 hh hcr hvs hlo hhi hN0 hN1 hv0 hv1
      hy hMy hwy
  | inter th u0 u1 u2 w0 w1 w2 =>
    exact sr2IvA_dual_inter hd hW hB hhd hpd hbase hsl hC hC0 hh hcr hvs hlo hhi hv0 hv1
      hyb hMyb hNyb

end Sr2IvADual

end Modular
end APSPResearch
