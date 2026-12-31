/-
  SPDX-License-Identifier: Apache-2.0
  Conditional reduction for the 90919/50000 Min-Plus convolution rate.
  Specializes an existing seven-site board to a different *spectral* tariff.
  The non-geometric argument uses the original single-source schedule.
  The only additional hypothesis to discharge is Boost.Curve.Aim38.
  No statement of the new exponent is inferred from the old exponent.
-/
import Submission.Paint.Parameters
import Submission.MinPlusLocal.Queries
import Submission.MinPlusLocal.BatchRAM
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 1024
/- Adapted for the 1.81838 bound from Submission/Curve/Aim.lean,
   josephbebel/3sum-egret-transfer dbba2b556222d784632faf652b020c89a65c78e5.
   Changes: new spectral tariff, scale, slot and time budgets, local namespaces. -/
/- Modified 2026-12 by Joseph Bebel for the Egret 3SUM transfer: new price and schedule.
   Earlier headers and bounds in this file refer to upstream. -/
/- OPT_12 direct rates for 3SUM (Z) < 1.81898960540. -/
/- Modified 2026-12-20 by Jerry Jiaheng Chen (@CubeJerry) with Google Antigravity
   for a 248 ppm row bias and tangent-ray repricing. See PROOF.md. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
/- OPT_12 direct rates for 3SUM (Z) < 1.81898960540. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
namespace Boost.Curve
open OAI.LinearAlgebra.SpectralBooks SiteTensor

def Aim38 : Prop := ∀ (φ : Character)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1),
    ∃ (X : Type) (_ : MetricSpace X) (P : SpectralPlacementPrices ℚ X) (a b c o : X),
      (∀ T : Raw.{0} (Fin 3) ℚ, P.price T ![a,b,c] = rawLogPrice φ r T) ∧
      0*dist b c + 266792479290*dist c a + 204204984554*dist a b +
      (693330812474*dist o a + 1403233666666*dist o b + 897535797026*dist o c) ≤ 1613451594034

end Boost.Curve
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 1024
/- Adapted for the 1.81838 bound from Submission/Curve/Rank.lean,
   josephbebel/3sum-egret-transfer dbba2b556222d784632faf652b020c89a65c78e5.
   Changes: new spectral tariff, scale, slot and time budgets, local namespaces. -/
/- Modified 2026-12 by Joseph Bebel for the Egret 3SUM transfer: new price and schedule.
   Earlier headers and bounds in this file refer to upstream. -/
/- OPT_12 direct rates for 3SUM (Z) < 1.81898960540. -/
/- Modified 2026-12-20 by Jerry Jiaheng Chen (@CubeJerry) with Google Antigravity
   for a 248 ppm row bias and tangent-ray repricing. See PROOF.md. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
/- OPT_12 direct rates for 3SUM (Z) < 1.81898960540. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
namespace Boost.Curve
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open Fintype (card)
open Filter Topology Offset
open scoped NNReal Classical


open private log_card from Submission.Curve.Rank
variable {X Y O E W V I : Type} [Fintype I] [Nonempty I] [Fintype X] [Fintype Y] [Fintype O]
  [Fintype E] [Fintype W] [Fintype V] [Nonempty X] [Nonempty Y] [Nonempty O]
  [Nonempty E] [Nonempty W] [Nonempty V]

set_option maxHeartbeats 1600000 in
private theorem ribbon_bound38 (placed : Aim38) {N : ℕ} (hN : 2 ≤ N) (D : X → Y → O → E → W → I → ℤ)
    (hx : card X ≤ N ^ 222333348630) (hy : card Y ≤ N ^ 630743317736) (ho : card O ≤ N ^ 1199028682112)
    (he : card E ≤ N ^ 533584958580) (hw : card W ≤ N ^ 0) (hv : card V ≤ N ^ 0) (hi : card I ≤ N ^ 408409969108)
    (φ : Character) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    rawLogPrice φ r (ofThree (fun x y z => (ribbon (V := V) D x y z : ℚ))) ≤
      1613451594034 * Real.logb 2 N := by
  obtain ⟨Z,inst,P,a,b,c,p,prices,pay⟩ := placed φ hr hr1
  rw [← prices]
  have hn := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  have ex := mul_le_mul_of_nonneg_right (log_card hx) (dist_nonneg (x := a) (y := p))
  have ey := mul_le_mul_of_nonneg_right (log_card hy) (dist_nonneg (x := c) (y := p))
  have eo := mul_le_mul_of_nonneg_right (log_card ho) (dist_nonneg (x := b) (y := p))
  have ee := mul_le_mul (log_card he) (P.diagonal_triangle_le_half_perimeter a c p)
    (P.diagonal_nonneg _) (by positivity)
  have ew := mul_le_mul (log_card hw) (P.diagonal_triangle_le_half_perimeter b c p)
    (P.diagonal_nonneg _) (by positivity)
  have ev := mul_le_mul_of_nonneg_right (log_card hv) (dist_nonneg (x := b) (y := c))
  have ei := mul_le_mul (log_card hi) (P.diagonal_triangle_le_half_perimeter a b p)
    (P.diagonal_nonneg _) (by positivity)
  have R := ribbon_price (V := V) D P a b c p
  norm_num only [Nat.cast_ofNat, Nat.cast_zero, dist_comm p a,dist_comm p b,dist_comm p c,dist_comm c a] at ex ey eo ee ew ev ei pay
  linarith only [ex,ey,eo,ee,ew,ev,ei,R,mul_le_mul_of_nonneg_right pay hn]

theorem ribbon_rank38 (placed : Aim38) {N t : ℕ} (hN : 2 ≤ N) (b : N ^ 1613451594034 < t) (D : X → Y → O → E → W → I → ℤ)
    (hx : card X ≤ N ^ 222333348630) (hy : card Y ≤ N ^ 630743317736) (ho : card O ≤ N ^ 1199028682112)
    (he : card E ≤ N ^ 533584958580) (hw : card W ≤ 1) (hv : card V ≤ 1) (hi : card I ≤ N ^ 408409969108) :
    PowerCheap (ribbon (V := V) D) t := by
  apply extract
  intro φ
  let T := ofThree (fun x y z => (ribbon (V := V) D x y z : ℚ))
  have H : Real.logb 2 (φ.val (ofRaw T) : ℝ) ≤ 1613451594034 * Real.logb 2 N := by
    have lim : Tendsto (fun r : ℝ => r) (𝓝[<] (1:ℝ)) (𝓝 1) := nhdsWithin_le_nhds
    rw [← one_mul (Real.logb 2 (φ.val (ofRaw T) : ℝ))]
    apply le_of_tendsto (lim.mul_const _)
    filter_upwards [lim.eventually (le_mem_nhds (by norm_num : (0:ℝ)<1)),
      self_mem_nhdsWithin] with r hr hr1
    exact ribbon_bound38 placed hN D hx hy ho he hw hv hi φ hr hr1
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have lim : (φ.val (ofRaw T) : ℝ) ≤ (N:ℝ) ^ (1613451594034:ℕ) := by
    by_contra! h
    have e := Real.logb_lt_logb (by norm_num : (1:ℝ)<2) (by positivity) h
    rw [Real.logb_pow, Nat.cast_ofNat] at e
    exact e.not_ge H
  exact lim.trans_lt (by exact_mod_cast b)

end Boost.Curve
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 1024
/- Adapted for the 1.81838 bound from Submission/Shell/Gate.lean,
   josephbebel/3sum-egret-transfer dbba2b556222d784632faf652b020c89a65c78e5.
   Changes: new spectral tariff, scale, slot and time budgets, local namespaces. -/
/- Modified 2026-12 by Joseph Bebel for the Egret 3SUM transfer: new price and schedule.
   Earlier headers and bounds in this file refer to upstream. -/
/- Revised for the localized price bound. See BREAK.md. -/
/- Modified 2026-12-20 by Jerry Jiaheng Chen (@CubeJerry) with Google Antigravity
   for a 248 ppm row bias and tangent-ray repricing. See PROOF.md. -/
/- Modified for the two-sided tilt and the 1.818989614 bound. See PROOF.md. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
open scoped Classical
open Fintype (card)
namespace Boost.Shell
open Offset Curve

open private word_add pack_labels contract swapScale map_rank interpolate from Submission.Shell.Gate
variable {G E C O A X : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup C]
  [Fintype G] [Fintype E] [Fintype O] [Nonempty O]
  [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
  {N k r j m : ℕ}

set_option maxHeartbeats 1000000 in
private theorem uncolored_rank38 (placed : Aim38) (P : Trip G E k → O → Prop)
    (split : G ≃ A × X)
    (lock : ∀ u v o, P u o → P v o → ∀ i, (split (u i).1.1).1 = (split (v i).1.1).1)
    {q : ℕ} (hq : 0 < q) (hN : 2 ≤ N) (hr : N^1613451594034 < r)
    (hx : card X ^ k ≤ N^222333348630) (hy : card G ^ k ≤ N^630743317736)
    (ho : q ≤ N^1199028682112) (he : j^k ≤ N^533584958580) (hi : card O / q + card A ^ k ≤ N^408409969108)
    (ha : Cheap (fun x y z : E => if x+y=z then 1 else 0) j) :
    PowerCheap (fun (x y : Wrd G k × Wrd E k) (o : O) =>
      if P (fun i => ((x.1 i, (x.2 - y.2) i), y.1 i)) o then 1 else 0) r := by
  obtain ⟨d,hd,α,β,γ,h⟩ := word_add k ha
  have hj : 0 < j^k := by
    by_contra! hzero
    have : IsEmpty (Fin (j^k)) := ⟨fun e => (Nat.not_lt_of_ge hzero) (Nat.zero_le _ |>.trans_lt e.isLt)⟩
    have H := h 0 0 0
    simp at H
    omega
  have : Nonempty (Fin (j^k)) := ⟨⟨0,hj⟩⟩
  let F (x y : Wrd G k) (o : O) (t : Wrd E k) : ℤ :=
    if P (fun i => ((x i,t i),y i)) o then 1 else 0
  let key (x : Wrd G k) : Wrd A k := fun i => (split (x i)).1
  let rest (x : Wrd G k) : Wrd X k := fun i => (split (x i)).2
  let label (o : O) : Wrd A k := if h : ∃ u, P u o then
    key (fun i => (h.choose i).1.1) else Classical.arbitrary _
  have hlabel (u : Trip G E k) (o : O) (hu : P u o) :
      label o = key (fun i => (u i).1.1) := by
    have hp : ∃ v, P v o := ⟨u,hu⟩
    unfold label
    rw [dif_pos hp]
    exact funext (lock _ _ o hp.choose_spec hu)
  obtain ⟨code,tag,htag⟩ := pack_labels hq label
  let I := Fin (card O / q + card (Wrd A k))
  have : Nonempty I := ⟨(code (Classical.arbitrary O)).1⟩
  have : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  let join (i : I) (x : Wrd X k) : Wrd G k := fun t => split.symm (tag i t,x t)
  let D (x : Wrd X k) (y : Wrd G k) (z : Fin q) (e : Fin (j^k)) (_ : Unit) (i : I) :=
    ∑ t, F (join i x) y (Function.invFun code (i,z)) t * γ t e
  have raw := ribbon_rank38 placed (V := Unit) hN hr D (by simpa [Wrd] using hx)
    (by simpa [Wrd] using hy) (by simpa using ho) (by simpa using he)
    (by simp) (by simp) (by simpa [I,Wrd] using hi)
  let U := Wrd G k × Wrd E k
  have left := contract raw (fun x : U => rest x.1) (fun y : U => y.1)
    (fun x i => if tag i = key x.1 then 1 else 0) (fun e x => α e x.2) (fun e y => β e (-y.2))
  apply swapScale hd
  convert map_rank left id code id using 1
  funext x o y
  simp only [id_eq,D,Prod.mk.eta,Function.leftInverse_invFun code.injective o,
    interpolate (d := d) α β γ h]
  by_cases hk : tag (code o).1 = key x.1
  · have hjn : join (code o).1 (rest x.1) = x.1 := by
      funext t
      simp [join,hk,key,rest]
    simp only [hk, if_true, one_mul, hjn, F]
  · have hp : ¬ P (fun i => ((x.1 i,(x.2-y.2) i),y.1 i)) o :=
      fun hp => hk ((htag o).trans (hlabel _ o hp))
    simp only [hk,hp,if_false,mul_zero,zero_mul]

theorem gate_rank38 (placed : Aim38) (P : Trip G E k → O → Prop)
    (split : G ≃ A × X)
    (lock : ∀ u v o, P u o → P v o → ∀ i, (split (u i).1.1).1 = (split (v i).1.1).1)
    {q : ℕ} (hq : 0 < q) (hN : 2 ≤ N) (hr : N^1613451594034 < r)
    (hx : card X ^ k ≤ N^222333348630) (hy : card G ^ k ≤ N^630743317736)
    (ho : q ≤ N^1199028682112) (he : j^k ≤ N^533584958580) (hi : card O / q + card A ^ k ≤ N^408409969108)
    (ha : Cheap (fun x y z : E => if x+y=z then 1 else 0) j)
    (hc : Cheap (fun x y z : C => if x+y=z then 1 else 0) m) :
    PowerCheap (gate (C := C) P) (r*m^k) := by
  let f (x : Wrd (Port G E C) k) :=
    (((fun i => (x i).1.1), (fun i => (x i).1.2)), (fun i => (x i).2))
  have raw := power_prod (uncolored_rank38 placed P split lock hq hN hr hx hy ho he hi ha) (word_add k hc)
  convert map_rank raw f f id using 1
  funext x y z
  simp only [gate,f,id_eq,Pi.sub_apply,ite_mul,one_mul,zero_mul,ite_and]
  rfl

end Boost.Shell
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 1024
/- Adapted for the 1.81838 bound from Submission/Paint/Price.lean,
   josephbebel/3sum-egret-transfer dbba2b556222d784632faf652b020c89a65c78e5.
   Changes: new spectral tariff, scale, slot and time budgets, local namespaces. -/
/- Modified 2026-12 by Joseph Bebel for the Egret 3SUM transfer: new price and schedule.
   Earlier headers and bounds in this file refer to upstream. -/
/- Revised for the localized price bound. See BREAK.md. -/
/- Modified 2026-12-20 by Jerry Jiaheng Chen (@CubeJerry) with Google Antigravity
   for a 248 ppm row bias and tangent-ray repricing. See PROOF.md. -/
/- Modified for the two-sided tilt and the 1.818989614 bound. See PROOF.md. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
open scoped Classical
open Fintype (card)
namespace Boost.Paint
open Joint Offset Tensor Shell Turn
open Mid (Bits)
open Mid.FrameBuild (bits_card)

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

open private plus vecRank refinePanel from Submission.Paint.Price
theorem priced38 (placed : Curve.Aim38) {bodyBits labelBits free drop : ℕ} {p g a x e l c f d h t o o' k T J b v N r W Ω : ℕ} [Fact p.Prime]
    (B : Board (Vec p g) (Vec p e × Vec p l) f d h t (2^o)) [roster : Roster B]
    (K : Vec p g × Vec p e × Vec p l → RBits f d) (hc : Canonical B K) (rep : B.rotor.reps (2^o'))
    {vv lower : ℕ} (thin : Thins B drop) (hdro : drop ≤ bodyBits-lower*b) (_hfree : free ≤ f)
    (parts : Vec p g ≃+ Vec p a × Vec p x)
    (fixed : ∀ u v, (B.loc u).1 = (B.loc v).1 → (parts u.1.1).1 = (parts v.1.1).1)
    (ha : (∑ a, B.rotor.area a) ≤ 2^(bodyBits+5))
    (hd : (∑ a, (B.dual a).card) ≤ 2^(free+labelBits+5)) (hz : (B.dual 0).card ≤ 2^f)
    (hlabel : 7^h ≤ 2^labelBits) (low : 2^lower ≤ 7^v) (upper : 7^v ≤ 2^vv)
    (hsize : h = J*v) (hJ : 0 < J) (hb : b ≤ J) (hk : 0 < k)
    (hN : 2 ≤ N) (hr : N^1613451594034 < r) (hx : (p^g)^k ≤ N^630743317736)
    (hsub : (p^x)^k ≤ N^222333348630) (hwire : 2*(p^a)^k ≤ N^408409969108)
    (ho : 2*((J+1)^k*((2^o)^k*2^(vv*((b+1)*k+J)))) ≤ N^1607438651220)
    (he : ((2*p)^(e+l))^k ≤ N^533584958580)
    (hpt : (p^g*(p^e*p^l)*p^g)^k ≤ r*((2*p)^c)^k)
    (hT : 0 < T) (hw : 7^h*(J+1)^2 ≤ T) (hm : (J+1)^k*(r*((2*p)^c)^k) ≤ T^k)
    (hl : R J * 2^(free+labelBits-lower*b)*(p^g*p^e) ≤ T)
    (hy : R J * 2^(bodyBits-lower*b) ≤ T)
    (tar : Tariff p l c (R J * 2^(bodyBits-lower*b)) (R J * 2^(bodyBits-lower*b-drop))
      (R J * 2^(labelBits-lower*b)*(card (Body f d) / 2^drop * p^e)) (p^e) T W Ω)
    (hwpos : 0 < W) (tc : (2*p)^(g+(g+(e+l))) ≤ T) (tp : 2^o'*(7^h*128) ≤ T) (tb : card (Body f d) ≤ T) :
    LargeOracle (Vec p g) (Vec p e) (Vec p l × Vec p c) k (T^k) := by
  obtain ⟨L,slots,sizes⟩ := support_counts B hlabel low upper hsize hJ hb ha hd hz
  obtain ⟨O,inst,ne,⟨P₀⟩,bound₀⟩ := panel B L b k vv slots
  obtain ⟨P,locking⟩ := refinePanel parts.toEquiv fixed P₀
  have vec (i : ℕ) : card (Vec p i) = p^i := by simp [Vec,ZMod.card]
  have hn : 0 < N := by omega
  have total := (Nat.mul_le_mul_left 2 bound₀).trans ho
  have bound : card O ≤ N^1607438651220 := by omega
  have grouped : card O / N^1199028682112 + (p^a)^k ≤ N^408409969108 := by
    have he : N^1607438651220 = N^408409969108 * N^1199028682112 := by rw [← pow_add]
    rw [he] at total
    have H := Nat.le_of_mul_le_mul_right (show 2*(card O / N^1199028682112) * N^1199028682112 ≤ N^408409969108 * N^1199028682112 by
      rw [mul_assoc]; exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans total) (pow_pos hn _)
    omega
  have rank := gate_rank38 placed (C := Vec p c) (m := (2*p)^c) P.accept parts.toEquiv locking
    (pow_pos hn 1199028682112) hN hr (by rw [vec]; exact hsub) (by rw [vec]; exact hx) le_rfl he
    (by rw [vec]; exact grouped)
    (by rw [pow_add]; exact plus (vecRank p e) (vecRank p l))
    (by convert addRank p c using 1; funext x y z; congr 1)
  have hr' : 0 < r := lt_trans (pow_pos hn _) hr
  have hp := (Fact.out (p := p.Prime)).pos
  have big : 0 < r*((2*p)^c)^k := by positivity
  have lower : N^1607438651220 ≤ r := (Nat.pow_le_pow_right hn (by decide : 1607438651220 ≤ 1613451594034)).trans hr.le
  have col := Nat.pow_le_pow_left (Nat.pow_le_pow_left (show p ≤ 2*p by omega) c) k
  have one : Single B L b k (r*((2*p)^c)^k) (Vec p c) := single P hk big (by
    simp only [Port,Wrd,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,vec]
    rw [mul_pow,mul_pow]
    refine Nat.mul_le_mul ?_ col
    have le := Nat.mul_le_mul hx ((Nat.pow_le_pow_left (Nat.pow_le_pow_left (show p ≤ 2*p by omega) (e+l)) k).trans he)
    rw [← pow_add] at le
    rw [← pow_add p e l]
    exact le.trans ((Nat.pow_le_pow_right hn (by decide : 630743317736+533584958580 ≤ 1607438651220)).trans lower))
    (by
      simp only [Wrd,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,vec]
      exact Nat.mul_le_mul (bound.trans lower) col) rank
  have dense : Many B L b k (r*((2*p)^c)^k) (Vec p c) := many hb
    (by simp only [Point,Fintype.card_prod,vec]; exact hpt) one
  let split (i j : ℕ) : Vec p (i+j) ≃+ Vec p i × Vec p j :=
    { toEquiv := (Fin.appendEquiv i j).symm, map_add' := by intros; rfl }
  let A := (split g e).symm
  let join := ((AddEquiv.refl (Vec p g)).prodCongr (split e l).symm).trans (split g (e+l)).symm
  let Q := (join.prodCongr (AddEquiv.refl (Vec p g))).trans (split (g+(e+l)) g).symm
  obtain ⟨z,act⟩ := rep
  choose a d' ha using act
  let φ : Fin (2^o') ≃ Bits o' := Fintype.equivOfCardEq (by rw [Fintype.card_fin,bits_card])
  let F : Album (Bits o') B.rotor := ⟨z ∘ φ.symm,fun w => (φ (a w),d' w),fun w => by
    simp only [Function.comp_apply,Equiv.symm_apply_apply,ha]⟩
  have group := plus (vecRank p g) (plus (vecRank p g) (plus (vecRank p e) (vecRank p l)))
  have seven : addition (Septs h) (7^h * 128) := by
    unfold addition; convert sevenRank h using 1; funext x y z; congr 1
  have bits := plus (binaryRank o') seven
  intro I scale length env D
  refine solve B K hc thin hdro F L A Q hT hw hm (by rw [vec,vec]; exact hl) hy (by rw [vec]; exact tar)
    hwpos group ?_ bits ?_ ?_ ?_ ?_ sizes dense D
  · simp only [Fintype.card_prod,vec,← pow_add]; exact Nat.pow_le_pow_left (by omega) _
  · rw [Fintype.card_prod,bits_card,septs_card]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by decide))
  · simpa only [← pow_add] using tc
  · simpa only [← pow_add] using tp
  · exact tb

end Boost.Paint
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 1024
/- Adapted for the 1.81838 bound from Submission/Paint/Parameters.lean,
   josephbebel/3sum-egret-transfer dbba2b556222d784632faf652b020c89a65c78e5.
   Changes: new spectral tariff, scale, slot and time budgets, local namespaces. -/
/- Modified 2026-12 by Joseph Bebel for the Egret 3SUM transfer: new price and schedule.
   Earlier headers and bounds in this file refer to upstream. -/
/- OPT_12 two-sided 5-parameter tilt schedule for 3SUM (Z) < 1.81898960540. -/
/- Modified 2026-12-20 by Jerry Jiaheng Chen (@CubeJerry) with Google Antigravity
   for a 248 ppm row bias and tangent-ray repricing. See PROOF.md. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
/- OPT_12 two-sided 5-parameter tilt schedule for 3SUM (Z) < 1.81898960540. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
open scoped Classical
namespace Boost.Paint
open Shell Joint Offset Filter Fintype

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 1024

namespace Cost38

private abbrev unitSize : ℕ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev position : ℕ := 36925668226493108089806655324571614579827128632122953842160903564743454606040348482416838791551362065113397031291352556737817080356161966478355913598489044732344577055610331458892783014007633391793604018644945739965647890528242617221722928919099661274611953848478830946337616572399372081292424946711765291941230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev k : ℕ := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev color : ℕ := position+k
private abbrev other : ℕ := unitSize-position-1
private abbrev trial : ℕ := 144912331772506891910193344675428385420172871367877046157839096435256545393959651517583161208448637934886602968708647443262182919643838033521644086401510955267655422944389668541107216985992366608206395981355054260034352109471757382778277071080900338725388046151521169053662383427600627918707575053288234708058770000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
private abbrev b : ℕ := 491853188109358178797244430772762345650822386000981729236219532990341932873949408705526219020201154
private abbrev g : ℕ := 63074331773506891910193344675428385420172871367877046157839096435256545393959651517583161208448637934886602968708647443262182919643838033521644086401510955267655422944389668541107216985992366608206395981355054260034352109471757382778277071080900338725388046151521169053662383427600627918707575053288234708058770
private abbrev u : ℕ := 36925668226493108089806655324571614579827128632122953842160903564743454606040348482416838791551362065113397031291352556737817080356161966478355913598489044732344577055610331458892783014007633391793604018644945739965647890528242617221722928919099661274611953848478830946337616572399372081292424946711765291941230
private abbrev lock : ℕ := 40840996910642962263212554040463255967058330814696315319961958268812641598781388975254470841800728305595171842958354533746435390734843868310815346959534125037667994188666430109353880520227821761885356268286980664586790386806699503249785759905069858366012090004746958766166524063786187272766252811845158365947097
private abbrev rest : ℕ := g-lock
private abbrev tint : ℕ := 16432827631338413927232146635470872747373895123551309016819265883304774121499448484106651006987713931229795838476278104709702975801426016851138846709751697180462360888683093084260723285479320285311538222410730449145384350016910697831790527265291275673337036637251605186614401631576621852339169959587946104582847
private abbrev c : ℕ := u-tint+1
private abbrev charge : ℕ := 235196495856831522017038801960042487327201023755674262858980169448048228727539796966523489798539075996343192869767630661447520056157587983329494760308240741912806937944293424543153506299486953677105142241055676189111032240545153315053513456184390936947948990485730436132952018203975993933631594906299711396524074
private abbrev rate : ℕ := 2*u-tint
private abbrev block : ℕ := 100000033482437615372331305807661411519300246467735966453733348302933381678245750427808658727489944003436305911063290472930684695336629946150167121763979075081343677926945419555717650175690302188950273193431687583
private abbrev tagG : ℕ := 1566626453880436912571987904254031066584945252265021406145896038090076519498657805543528551798637763002631
private abbrev shiftG : ℕ := 11586561957233984459619547803383679986998941216671199441341336316636933221427251324156821181182478368709281
private abbrev digits (a : ℕ) : ℕ := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*a
private abbrev down (a : ℕ) : ℕ := 2807354922057604107441969317231830808641026625966140783677291724070320848862192986497860999170210785107360*a
private abbrev up (a : ℕ) : ℕ := 2807354922057604107441969317231830808641026625966140783677291724070320848862192986497860999170210785107361*a
private abbrev width := down (tagG+shiftG)
private abbrev upperWidth := up (tagG+shiftG)
private abbrev loss := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev scale : ℕ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev time : ℕ := 181837999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem below (a B : ℕ) : 2^(down a*B) ≤ 7^(digits a*B) := by
  have h : 2^2807354922057604107441969317231830808641026625966140783677291724070320848862192986497860999170210785107360 ≤ (7:ℕ)^1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    have hh := Phase.powerLower_ok 7 1 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 2807354922057604107441969317231830808641026625966140783677291724070320848862192986497860999170210785107360 (by decide +kernel) (by decide)
    simp only [Nat.cast_ofNat,Nat.cast_one,div_one] at hh
    exact_mod_cast hh
  unfold down digits
  rw [mul_assoc,mul_assoc,pow_mul 2,pow_mul 7]
  exact Nat.pow_le_pow_left h (a*B)

private theorem above (a B : ℕ) : 7^(digits a*B) ≤ 2^(up a*B) := by
  have h : 7^1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ (2:ℕ)^2807354922057604107441969317231830808641026625966140783677291724070320848862192986497860999170210785107361 := by
    have hh := Phase.power_ok 7 1 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 2807354922057604107441969317231830808641026625966140783677291724070320848862192986497860999170210785107361 (by decide +kernel) (by decide)
    simp only [Nat.cast_ofNat,Nat.cast_one,div_one] at hh
    exact_mod_cast hh
  unfold up digits
  rw [mul_assoc,mul_assoc,pow_mul 7,pow_mul 2]
  exact Nat.pow_le_pow_left h (a*B)

private def fold (p m n : ℕ) (he : m=n*k) : Vec p m ≃+ Wrd (Vec p n) k := by
  subst m
  exact { toFun := Bridge.pack, invFun := Packing.unpack,
          left_inv := fun x => Bridge.pack_inj (Packing.pack_unpack _),
          right_inv := Packing.pack_unpack, map_add' := by intros; rfl }

private def merge (p m n t : ℕ) (he : m+n=t) : Vec p m × Vec p n ≃+ Vec p t := by
  subst t
  let split : Vec p (m+n) ≃+ Vec p m × Vec p n :=
    { toEquiv := (Fin.appendEquiv m n).symm, map_add' := by intros; rfl }
  exact split.symm

private theorem color_bound (p l b c : ℕ) (hb : c ≤ b) (hp : 2 ^ b ≤ p) :
    (2*p)^(c*l) ≤ (p^l)^(c+1) := by
  rw [pow_mul,mul_pow,pow_right_comm p l (c+1),pow_succ' p c]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide) hb).trans hp)) _

private theorem bit_bound (p l c : ℕ) (hb : c ≤ unitSize) (hp : 2^unitSize ≤ p) (h : 0 < p) :
    2^(c*(l*(Nat.log 2 p + 1))) ≤ (p^l)^(c+1) := by
  refine le_trans ?_ (color_bound p l unitSize c hb hp)
  rw [← mul_assoc,mul_comm (c*l),pow_mul,pow_succ']
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ h.ne')) _

private theorem box_bound (j m P : ℕ) (small : j+1 ≤ P) : (j+1)^m ≤ P^m :=
  Nat.pow_le_pow_left small _

private theorem color_bits (p l c b : ℕ) (hc : c ≤ b) (hb : 2^b ≤ p) :
    2^(c*l) ≤ (p^l)^1 := by
  rw [pow_one,pow_mul]; exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide : 0 < 2) hc).trans hb) _

private def layers (p i j : ℕ) : Wrd (Vec p (i+j)) k ≃+ Wrd (Vec p i × Vec p j) k :=
  { toEquiv := Equiv.piCongrRight (fun _ => (merge p i j (i+j) rfl).symm.toEquiv)
    map_add' := by intro x y; funext a; exact map_add (merge p i j (i+j) rfl).symm _ _ }

private theorem big (c B : ℕ) (hB : 0 < B) : c ≤ c * B := Nat.le_mul_of_pos_right c hB

private theorem capacity (p l m i w : ℕ) (hl : 0 < l)
    (ha : lock+i+(1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000+20)+6*block ≤ m*block)
    (hb : w*block+(lock+i)+4 ≤ 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*block) :
    let B := l*(Nat.log 2 p+1)
    let n := block*B
    Phase.Space p (250156376414658612369391272432266309553605493604229443214727253361473302370553405096101542041449486*n) (lock*l) (i*l) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 n (m*n) (408409832360862287359690837258037837268352705442691114389588686871433518247752604623942408451085966*n) (w*n) := by
  let B := l*(Nat.log 2 p+1)
  have hB : 0 < B := Nat.mul_pos hl (Nat.succ_pos _)
  dsimp only
  constructor
  · rw [← add_mul lock,mul_assoc (lock+i)]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (big _ B hB) _) _) ?_
    rw [← add_mul,← mul_assoc 6,← add_mul,← mul_assoc m]
    exact Nat.mul_le_mul_right B ha
  · rw [mul_assoc lock]
    have ok : lock+(1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000+20)+6*block ≤ 408409832360862287359690837258037837268352705442691114389588686871433518247752604623942408451085966*block := by decide
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (big _ B hB) _) _) ?_
    rw [← add_mul,← mul_assoc 6,← add_mul,← mul_assoc 408409832360862287359690837258037837268352705442691114389588686871433518247752604623942408451085966]
    exact Nat.mul_le_mul_right B ok
  · rw [← add_mul lock,mul_assoc (lock+i)]
    refine le_trans (Nat.add_le_add_left (big 4 B hB) _) ?_
    rw [← mul_assoc w,← add_mul,← add_mul,← mul_assoc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
    exact Nat.mul_le_mul_right B hb
  · exact Nat.le_mul_of_pos_left _ (by decide)


theorem at_size (placed : Curve.Aim38) (p l : ℕ) [Fact p.Prime] (hp : 8 ≤ p) (hb : 2^unitSize ≤ p) (hl : 0 < l)
    (high : 2^1024 ≤ p) (hlg : (2^(1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000+20)*(800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000+1)^2) ≤ l) :
    JointOracle (Vec p (1*l) × Vec p (other*l)) (Vec p (position*l)) (Vec p (color*l))
      ((p^l)^trial) := by
  let B := l*(Nat.log 2 p+1)
  let n := block*B
  let v := digits (tagG+shiftG)*B
  let tagCount := digits (tagG*k)*B
  let shiftCount := digits (shiftG*k)*B
  let P := p^l
  let N := P^scale
  let T := P^time
  let r := N^1613451594034*P
  have h : 0 < p := lt_of_lt_of_le (by decide) hp
  have hP : 2 ≤ P := (show 2 ≤ p from le_trans (by decide) hp).trans (Nat.le_self_pow hl.ne' _)
  have hn : 0 < P := lt_of_lt_of_le (by decide) hP
  have hN : 2 ≤ N := hP.trans (Nat.le_self_pow (by decide : scale ≠ 0) _)
  have hB : 0 < B := Nat.mul_pos hl (Nat.succ_pos _)
  have nlarge : 65536 ≤ n := (show 65536 ≤ block by decide).trans (Nat.le_mul_of_pos_right _ hB)
  have bits (i : ℕ) (hi : i ≤ unitSize) : 2^(i*B) ≤ P^(i+1) := bit_bound p l i hi hb h
  have groups (i : ℕ) : p^(i*l) = P^i := by unfold P; rw [mul_comm i l,pow_mul]
  have cb (i : ℕ) (hi : i ≤ unitSize) : (2*p)^(i*l) ≤ P^(i+1) := color_bound p l unitSize i hi hb
  have small : R k ≤ P^1 := by
    rw [pow_one]
    exact (show R k ≤ 2^1024 by decide).trans (high.trans (Nat.le_self_pow hl.ne' _))
  have small2 : (k+1)^2 ≤ P^1 := (Nat.le_mul_of_pos_left _ (by decide : 0 < 1024)).trans small
  have small1 : k+1 ≤ P := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (by simpa using small2)
  have gr := (merge p (1*l) (other*l) (1*l+other*l) rfl).trans
    (fold p _ (g*l) (by rw [← add_mul,mul_right_comm]; rfl))
  have ep := fold p (position*l) (u*l) (by rw [mul_right_comm u l]; rfl)
  have cp := (fold p (color*l) (tint*l+c*l) (by rw [← add_mul,mul_right_comm (tint+c) l]; rfl)).trans
    (layers p (tint*l) (c*l))
  intro I ns s env D
  refine compress (T := T^k) (b := P^trial) (by decide : 0 < k) gr ep cp ?_ ?_ D
  · simp only [Vec,card_fun,card_fin,ZMod.card,groups]
    unfold T
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right hn (by decide)
  let parts := (merge p (lock*l) (rest*l) (g*l) (by rw [← add_mul]; rfl)).symm
  let s := 4398076486326894684590213999629426269110066647877903960357490327940890045109822676811083889291475069521141590122281525172928090148587355952479120823440077103672712286869031211497039748493630180792529811297464159999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999
  let j := rest+(u+tint)-s
  let I₀ := Phase.Bills.income n
  have hlarge : (2^(1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000+20)*(800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000+1)^2) ≤ 250156376414658612369391272432266309553605493604229443214727253361473302370553405096101542041449486*n := by
    refine hlg.trans ((Nat.le_mul_of_pos_right l (Nat.succ_pos (Nat.log 2 p))).trans ?_)
    exact (Nat.le_mul_of_pos_left B (by decide : 0 < block)).trans (Nat.le_mul_of_pos_left _ (by decide))
  have riches : Phase.Rich I₀ p (lock*l) (j*l) (rest*l) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 n := by
    have xx := capacity p l 1120347136330584194928162972207848487456551957888617833712238887909703401864961556175836571201115463 j 0 hl (by unfold j s; decide) (by unfold j s; decide)
    simp only [zero_mul] at xx
    exact Phase.Bills.rich hlarge xx (capacity p l 630743106546901756274118142035440132187661199405627931632536136835467998719766666198737980874246197 rest 1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801 hl (by decide) (by decide))
  have ht' : 2^(s*l*(Nat.log 2 p+1)+1) ≤ 7^tagCount := by
    rw [mul_assoc s]
    refine le_trans (Nat.pow_le_pow_right (by decide) ?_) (below (tagG*k) B)
    refine le_trans (Nat.add_le_add le_rfl (big 1 B hB)) ?_
    rw [← add_mul]; exact Nat.mul_le_mul_right B (show s+1 ≤ down (tagG*k) by unfold s; decide)
  have tagTop : 7^tagCount ≤ 2^(43980750137441719304197615694173917115275403164846166623083395963833562479678350936628681387366816*n) := by
    rw [← mul_assoc 43980750137441719304197615694173917115275403164846166623083395963833562479678350936628681387366816 block B]
    exact (above _ B).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide)))
  have shiftTop : 7^shiftCount ≤ 2^(325275808493392476684408816953468530832462696505197908624491823630472196614058077997883757168413426*n) := by
    rw [← mul_assoc 325275808493392476684408816953468530832462696505197908624491823630472196614058077997883757168413426 block B]
    exact (above _ B).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide)))
  have length : k*v = tagCount+shiftCount := by
    unfold tagCount shiftCount v; rw [← mul_assoc,← add_mul]; rfl
  have labelTop : 7^(k*v) ≤ 2^(369256558630834195988606432647642447947738099670044075247575219594305759093736428934512438555780242*n) := by
    rw [length,pow_add]; exact (Nat.mul_le_mul tagTop shiftTop).trans_eq (by rw [← pow_add]; rw [← add_mul])
  have bottom : 2^(369256558630834195988606432647642447947738099670044075247575219594305759093736428934512438555780242*n) ≤ 7^(k*v) * 2^(loss*B) := by
    rw [length,show tagCount+shiftCount = digits ((tagG+shiftG)*k)*B by unfold tagCount shiftCount; rw [← add_mul]; rfl]
    refine le_trans ?_ (Nat.mul_le_mul_right _ (below _ B))
    rw [← pow_add,← add_mul,← mul_assoc 369256558630834195988606432647642447947738099670044075247575219594305759093736428934512438555780242 block B]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨board,inst,row,thin,canon,fixed,rep,ha,hd,hz⟩ := make (p := p) (c := g*l) (u := u*l) (l := tint*l)
    (j := j*l) (k := s*l) nlarge length tagTop shiftTop bottom parts (le_trans (by decide) hp)
    (by rw [← add_mul u tint,← add_mul rest,← add_mul j,
        show rest+(u+tint) = j+s by unfold j s; decide])
    I₀ (fun form => Phase.Bills.fits form _) riches (Nat.mul_le_mul_right n (by decide)) (Nat.mul_le_mul_right n (by decide)) ht'
  have hr : N^1613451594034 < r := lt_of_eq_of_lt (mul_one _).symm (Nat.mul_lt_mul_of_pos_left hP (by positivity))
  have hT : 0 < T := pow_pos hn _
  have body : card (Turn.Body (630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) (Nat.pair tagCount (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n))) ≤ P^(1795075385040052005889936522720038083990513858394452269126174169494146679073552186609339475677513218*block+1) := by
    rw [Wheel.Sites.Site.body_pair_card]
    refine (Nat.mul_le_mul_right _ tagTop).trans ?_
    rw [← pow_add,show 43980750137441719304197615694173917115275403164846166623083395963833562479678350936628681387366816*n+(630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n+1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n)=1795075385040052005889936522720038083990513858394452269126174169494146679073552186609339475677513218*n by rw [← add_mul,← add_mul],← mul_assoc 1795075385040052005889936522720038083990513858394452269126174169494146679073552186609339475677513218 block B]
    exact bits _ (by decide)
  have gamma : R k * 2^(1795075385040052005889936522720038083990513858394452269126174169494146679073552186609339475677513218*n-width*B*b) ≤ P^(1795075385040052005889936522720038083990513858394452269126174169494146679073552186609339475677513218*block-width*b+1+1) := by
    rw [← mul_assoc 1795075385040052005889936522720038083990513858394452269126174169494146679073552186609339475677513218 block B,mul_right_comm width,← Nat.sub_mul,pow_add P _ 1,mul_comm (P^(_+1))]
    exact Nat.mul_le_mul small (bits _ (by decide))
  have labelPay : 7^(k*v) ≤ P^(369256558630834195988606432647642447947738099670044075247575219594305759093736428934512438555780242*block+1) := by
    refine labelTop.trans ?_
    rw [← mul_assoc 369256558630834195988606432647642447947738099670044075247575219594305759093736428934512438555780242 block B]; exact bits _ (by decide)
  have repPay : 2^(1425818826409217809901330090072395636042775758724408193878598949899840919979815757674827037121732976*n+loss*B+5) ≤ P^(1425818826409217809901330090072395636042775758724408193878598949899840919979815757674827037121732976*block+loss+1+1) := by
    rw [pow_add,← mul_assoc 1425818826409217809901330090072395636042775758724408193878598949899840919979815757674827037121732976 block B,← add_mul,pow_add P _ 1]
    exact Nat.mul_le_mul (bits _ (by decide)) ((show 2^5 ≤ R k by decide).trans small)
  have tokens : 2^(1425818826409217809901330090072395636042775758724408193878598949899840919979815757674827037121732976*n-729059859443315668098142117257164575707199167962043440032271507689233948103978161537723106421*n+loss*B+7) ≤ P^(1425818826409217809901330090072395636042775758724408193878598949899840919979815757674827037121732976*block-729059859443315668098142117257164575707199167962043440032271507689233948103978161537723106421*block+loss+1+1) := by
    rw [pow_add,← mul_assoc 1425818826409217809901330090072395636042775758724408193878598949899840919979815757674827037121732976 block B,← mul_assoc 729059859443315668098142117257164575707199167962043440032271507689233948103978161537723106421 block B,← Nat.sub_mul,← add_mul,pow_add P _ 1]
    exact Nat.mul_le_mul (bits _ (by decide)) ((show 2^7 ≤ R k by decide).trans small)
  have spend : R k * 2^(1795075385040052005889936522720038083990513858394452269126174169494146679073552186609339475677513218*n-width*B*b-4315633475555431901898977600991110564035252544407959285830075501346372876100570629335747450355*n) ≤ P^(1795075385040052005889936522720038083990513858394452269126174169494146679073552186609339475677513218*block-width*b-4315633475555431901898977600991110564035252544407959285830075501346372876100570629335747450355*block+1+1) := by
    rw [← mul_assoc 1795075385040052005889936522720038083990513858394452269126174169494146679073552186609339475677513218 block B,mul_right_comm width,← Nat.sub_mul,← mul_assoc 4315633475555431901898977600991110564035252544407959285830075501346372876100570629335747450355 block B,
      ← Nat.sub_mul,pow_add P _ 1,mul_comm (P^(_+1))]
    exact Nat.mul_le_mul small (bits _ (by decide))
  have slim : card (Turn.Body (630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) (Nat.pair tagCount (1120347212722232974879718866012823043577013220571433762911268806619343771501231068903343477668449801*n))) / 2^(4315633475555431901898977600991110564035252544407959285830075501346372876100570629335747450355*n) ≤
      P^(1795075385040052005889936522720038083990513858394452269126174169494146679073552186609339475677513218*block-4315633475555431901898977600991110564035252544407959285830075501346372876100570629335747450355*block+1) := by
    refine le_trans ?_ (bits _ (by decide))
    refine Nat.div_le_of_le_mul ?_
    rw [Wheel.Sites.Site.body_pair_card]
    refine (Nat.mul_le_mul_right _ tagTop).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by rw [← add_mul,← add_mul,← mul_assoc _ block B,← mul_assoc _ block B,← add_mul]; exact Nat.mul_le_mul_right _ (by decide))
  have hdro : 4315633475555431901898977600991110564035252544407959285830075501346372876100570629335747450355*n ≤ 1795075385040052005889936522720038083990513858394452269126174169494146679073552186609339475677513218*n-width*B*b := by
    rw [← mul_assoc 1795075385040052005889936522720038083990513858394452269126174169494146679073552186609339475677513218 block B,mul_right_comm width,← Nat.sub_mul,← mul_assoc 4315633475555431901898977600991110564035252544407959285830075501346372876100570629335747450355 block B]
    exact Nat.mul_le_mul_right _ (by decide)
  intro I' scale' len' env' D'
  refine priced38 placed (J := k) (b := b) (v := v) (W := P^rate) (Ω := P^charge)
    (drop := 4315633475555431901898977600991110564035252544407959285830075501346372876100570629335747450355*n) (bodyBits := 1795075385040052005889936522720038083990513858394452269126174169494146679073552186609339475677513218*n) (free := 630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n-4315633475555431901898977600991110564035252544407959285830075501346372876100570629335747450355*n)
    (o := 1425818826409217809901330090072395636042775758724408193878598949899840919979815757674827037121732976*n-729059859443315668098142117257164575707199167962043440032271507689233948103978161537723106421*n+loss*B+7) board (roster := inst) row canon rep thin hdro (Nat.sub_le ..) parts fixed ha hd hz
    labelTop (below (tagG+shiftG) B) (above (tagG+shiftG) B) rfl (by decide) (by decide) (by decide)
    hN hr ?_ ?_ ?_ ?_ ?_ ?_ hT ?_ ?_ ?_ ?_ ?_ (pow_pos hn _) ?_ ?_ ?_ D'
  · rw [groups,← pow_mul P]
    unfold N; rw [← pow_mul P]; exact Nat.pow_le_pow_right hn (by decide)
  · rw [groups,← pow_mul P]
    unfold N; rw [← pow_mul P]; exact Nat.pow_le_pow_right hn (by decide)
  · rw [groups]
    refine (Nat.mul_le_mul_right _ (show 2 ≤ P^1 by simpa using hP)).trans ?_
    unfold N; simp only [← pow_mul P,← pow_add P]; exact Nat.pow_le_pow_right hn (by decide)
  · have labels := bits (upperWidth*((b+1)*k+k)) (by decide)
    rw [mul_right_comm upperWidth] at labels
    refine (Nat.mul_le_mul (show 2 ≤ P^1 by simpa using hP) (Nat.mul_le_mul (box_bound k k P small1)
      (Nat.mul_le_mul (Nat.pow_le_pow_left tokens k) labels))).trans ?_
    unfold N; simp only [← pow_mul P,← pow_add P]
    exact Nat.pow_le_pow_right hn (by decide)
  · rw [← add_mul u tint]
    refine (Nat.pow_le_pow_left (cb (u+tint) (by decide)) k).trans ?_
    unfold N; simp only [← pow_mul P]; exact Nat.pow_le_pow_right hn (by decide)
  · have low : P^c ≤ (2*p)^(c*l) := by rw [← groups]; exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide)) _
    refine le_trans ?_ (Nat.mul_le_mul_left r (Nat.pow_le_pow_left low k))
    unfold r N
    rw [groups,groups,groups]
    simp only [← pow_add P,← pow_mul P,← pow_succ P]
    exact Nat.pow_le_pow_right hn (by decide)
  · refine (Nat.mul_le_mul labelPay small2).trans ?_
    rw [← pow_add]; exact Nat.pow_le_pow_right hn (by decide)
  · refine (Nat.mul_le_mul (box_bound k k P small1) (Nat.mul_le_mul_left r
      (Nat.pow_le_pow_left (cb c (by decide)) k))).trans ?_
    unfold r N T
    simp only [← pow_mul P,← pow_succ P,← pow_add P]
    exact Nat.pow_le_pow_right hn (by decide)
  · unfold n
    rw [groups,groups,← mul_assoc 630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601,← mul_assoc 4315633475555431901898977600991110564035252544407959285830075501346372876100570629335747450355,← Nat.sub_mul,← mul_assoc 369256558630834195988606432647642447947738099670044075247575219594305759093736428934512438555780242,mul_right_comm width,
      ← add_mul,← Nat.sub_mul]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul small (bits _ (by decide)))).trans ?_
    rw [← pow_add,← pow_add,← pow_add]; exact Nat.pow_le_pow_right hn (by decide)
  · exact gamma.trans (Nat.pow_le_pow_right hn (by decide))
  · have col : 2^(c*l) ≤ P^1 := color_bits p l c unitSize (by decide) hb
    have tintBits := color_bits p l (2*tint) unitSize (by decide) hb
    rw [mul_assoc 2 tint,pow_mul 2 2] at tintBits
    have four : 4^(tint*l) ≤ P^1 := tintBits
    have three : 3 ≤ P^1 := (show 3 ≤ R k by decide).trans small
    have power : p^(2*(tint*l)) = P^(2*tint) := by rw [← mul_assoc,groups]
    rw [groups]
    constructor
    · unfold n
      rw [← mul_assoc 369256558630834195988606432647642447947738099670044075247575219594305759093736428934512438555780242 block,mul_right_comm width,← Nat.sub_mul]
      refine (Nat.mul_le_mul (Nat.mul_le_mul small (bits _ (by decide)))
        (Nat.mul_le_mul_right _ slim)).trans ?_
      simp only [← pow_add]; exact Nat.pow_le_pow_right hn (by decide)
    · rw [groups]
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ gamma))).trans ?_
      simp only [← pow_add]; exact Nat.pow_le_pow_right hn (by decide)
    · rw [groups]
      refine (Nat.mul_le_mul_left _ spend).trans ?_
      simp only [← pow_add]; exact Nat.pow_le_pow_right hn (by decide)
    · rw [power,groups]
      refine (Nat.mul_le_mul col (Nat.mul_le_mul four (Nat.mul_le_mul_right _ three))).trans ?_
      unfold T; simp only [← pow_add]; exact Nat.pow_le_pow_right hn (by decide)
    · rw [power]
      refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul four (Nat.mul_le_mul_right _ three))).trans ?_
      unfold T; simp only [← pow_add]; exact Nat.pow_le_pow_right hn (by decide)
  · rw [← add_mul u tint,← add_mul g,← add_mul g]
    exact (cb _ (by decide)).trans (Nat.pow_le_pow_right hn (by decide))
  · refine (Nat.mul_le_mul repPay (Nat.mul_le_mul labelPay ((show 128 ≤ R k by decide).trans small))).trans ?_
    rw [← pow_add,← pow_add]; exact Nat.pow_le_pow_right hn (by decide)
  · exact body.trans (Nat.pow_le_pow_right hn (by decide))

end Cost38
end Boost.Paint
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 1024
/- Adapted for the 1.81838 bound from Submission/Joint/FinalParams.lean,
   josephbebel/3sum-egret-transfer dbba2b556222d784632faf652b020c89a65c78e5.
   Changes: new spectral tariff, scale, slot and time budgets, local namespaces. -/
/- Modified 2026-12 by Joseph Bebel for the Egret 3SUM transfer: new price and schedule.
   Earlier headers and bounds in this file refer to upstream. -/
/- Revised for the localized price bound. See BREAK.md. -/
/- Modified 2026-12-21 for a tighter 248 ppm schedule. See UPDATE.md. -/
/- Modified 2026-12-20 by Jerry Jiaheng Chen (@CubeJerry) with Google Antigravity
   for a 248 ppm row bias and tangent-ray repricing. See PROOF.md. -/
/- Modified for the two-sided tilt and the 1.818989614 bound. See PROOF.md. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
namespace Boost.Joint.Final
open Offset

def spec38 (p l n d k s t : ℕ) : Prop :=
  k = (1*l+63074331773506891910193344675428385420172871367877046157839096435256545393959651517583161208448637934886602968708647443262182919643838033521644086401510955267655422944389668541107216985992366608206395981355054260034352109471757382778277071080900338725388046151521169053662383427600627918707575053288234708058769999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999*l+36925668226493108089806655324571614579827128632122953842160903564743454606040348482416838791551362065113397031291352556737817080356161966478355913598489044732344577055610331458892783014007633391793604018644945739965647890528242617221722928919099661274611953848478830946337616572399372081292424946711765291941230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*l)*s ∧ 0 < s ∧ t = ((p^l)^181837999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)^s ∧
  n ≤ p^(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999*l*s) ∧ (d^2)^8 ≤ p^(l*s)

variable {p l r m n d s g : ℕ}

theorem batch_safe38 (hp : 0 < p) (n d s t : ℕ)
    (h : spec38 p l n d ((1*l+63074331773506891910193344675428385420172871367877046157839096435256545393959651517583161208448637934886602968708647443262182919643838033521644086401510955267655422944389668541107216985992366608206395981355054260034352109471757382778277071080900338725388046151521169053662383427600627918707575053288234708058769999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999*l+36925668226493108089806655324571614579827128632122953842160903564743454606040348482416838791551362065113397031291352556737817080356161966478355913598489044732344577055610331458892783014007633391793604018644945739965647890528242617221722928919099661274611953848478830946337616572399372081292424946711765291941230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*l)*s) s t) :
    n ≤ ((p^l)^144912331772506891910193344675428385420172871367877046157839096435256545393959651517583161208448637934886602968708647443262182919643838033521644086401510955267655422944389668541107216985992366608206395981355054260034352109471757382778277071080900338725388046151521169053662383427600627918707575053288234708058770000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)^s ∧ p^(36925668226493108089806655324571614579827128632122953842160903564743454606040348482416838791551362065113397031291352556737817080356161966478355913598489044732344577055610331458892783014007633391793604018644945739965647890528242617221722928919099661274611953848478830946337616572399372081292424946711765291941230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*l*s)*((p^l)^144912331772506891910193344675428385420172871367877046157839096435256545393959651517583161208448637934886602968708647443262182919643838033521644086401510955267655422944389668541107216985992366608206395981355054260034352109471757382778277071080900338725388046151521169053662383427600627918707575053288234708058770000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)^s ≤ t ∧ n*p^((1*l+63074331773506891910193344675428385420172871367877046157839096435256545393959651517583161208448637934886602968708647443262182919643838033521644086401510955267655422944389668541107216985992366608206395981355054260034352109471757382778277071080900338725388046151521169053662383427600627918707575053288234708058769999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999*l)*s) ≤ t := by
  obtain ⟨_,_,rfl,hn,_⟩ := h
  refine ⟨hn.trans ?_,?_,(Nat.mul_le_mul_right _ hn).trans ?_⟩
  · simp only [← pow_mul]
    exact Nat.pow_le_pow_right hp (by linarith only [Nat.zero_le (l*s)])
  · simp only [← pow_mul,← pow_add]
    exact le_of_eq (congrArg (fun a => p^a) (by ring))
  · simp only [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right hp (by linarith only [Nat.zero_le (l*s)])

theorem paired_safe38 (hp : 1 < p) (hl : 0 < l) (hr : 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ r)
    (hdet : (2*(8*r)).factorial*g^(2*(8*r)) < p)
    (n d k s t : ℕ) (h : spec38 p l n d k s t) :
    k = (1*l+63074331773506891910193344675428385420172871367877046157839096435256545393959651517583161208448637934886602968708647443262182919643838033521644086401510955267655422944389668541107216985992366608206395981355054260034352109471757382778277071080900338725388046151521169053662383427600627918707575053288234708058769999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999*l+36925668226493108089806655324571614579827128632122953842160903564743454606040348482416838791551362065113397031291352556737817080356161966478355913598489044732344577055610331458892783014007633391793604018644945739965647890528242617221722928919099661274611953848478830946337616572399372081292424946711765291941230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*l)*s ∧ 0 < t ∧
      (2*p)^(36925668226493108089806655324571614579827128632122953842160903564743454606040348482416838791551362065113397031291352556737817080356161966478355913598489044732344577055610331458892783014007633391793604018644945739965647890528242617221722928919099661274611953848478830946337616572399372081292424946711765291941231000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*l*s)*(n*p^((1*l+63074331773506891910193344675428385420172871367877046157839096435256545393959651517583161208448637934886602968708647443262182919643838033521644086401510955267655422944389668541107216985992366608206395981355054260034352109471757382778277071080900338725388046151521169053662383427600627918707575053288234708058769999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999*l)*s)*(p^(36925668226493108089806655324571614579827128632122953842160903564743454606040348482416838791551362065113397031291352556737817080356161966478355913598489044732344577055610331458892783014007633391793604018644945739965647890528242617221722928919099661274611953848478830946337616572399372081292424946711765291941230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*l*s))^(8*r)*d^(2*(8*r))*
        ((2*(8*r)).factorial*g^(2*(8*r)))^2) < (p^(8*r))^(36925668226493108089806655324571614579827128632122953842160903564743454606040348482416838791551362065113397031291352556737817080356161966478355913598489044732344577055610331458892783014007633391793604018644945739965647890528242617221722928919099661274611953848478830946337616572399372081292424946711765291941231000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*l*s) := by
  obtain ⟨hk,hs,rfl,hn,hd⟩ := h
  exact ⟨hk,by positivity,potential_lt hp hl hs hr hn hd hdet.le⟩

end Boost.Joint.Final
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 1024
/- Adapted for the 1.81838 bound from Submission/Joint/FinalSchedule.lean,
   josephbebel/3sum-egret-transfer dbba2b556222d784632faf652b020c89a65c78e5.
   Changes: new spectral tariff, scale, slot and time budgets, local namespaces. -/
/- Modified 2026-12 by Joseph Bebel for the Egret 3SUM transfer: new price and schedule.
   Earlier headers and bounds in this file refer to upstream. -/
/- Revised for the localized price bound. See BREAK.md. -/
/- Modified 2026-12-21 for a tighter 248 ppm schedule. See UPDATE.md. -/
/- Modified 2026-12-20 by Jerry Jiaheng Chen (@CubeJerry) with Google Antigravity
   for a 248 ppm row bias and tangent-ray repricing. See PROOF.md. -/
/- Modified for the two-sided tilt and the 1.818989614 bound. See PROOF.md. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
namespace Boost.Joint.Final
open Boost.Joint.Step (steps input_lt dim_power dim_le log_budget)

variable {p B l s n κ b : ℕ}

def meter38 (p l : ℕ) (s : ℕ → ℕ) (n : ℕ) := ((p^l)^181837999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)^(s n)

theorem safe38 (hb : 799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999992*κ + 10 ≤ b) (hB : 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ B) (hl : 0 < l) (hp : 2^(8*B) ≤ p) :
    Offset.Finish.Safe p κ b (1*l+63074331773506891910193344675428385420172871367877046157839096435256545393959651517583161208448637934886602968708647443262182919643838033521644086401510955267655422944389668541107216985992366608206395981355054260034352109471757382778277071080900338725388046151521169053662383427600627918707575053288234708058769999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999*l+36925668226493108089806655324571614579827128632122953842160903564743454606040348482416838791551362065113397031291352556737817080356161966478355913598489044732344577055610331458892783014007633391793604018644945739965647890528242617221722928919099661274611953848478830946337616572399372081292424946711765291941230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*l) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (spec38 p l) (steps (B*l)) (meter38 p l (steps (B*l))) := by
  have hL : 10 ≤ B*l := (show 10 ≤ B by omega).trans (Nat.le_mul_of_pos_right _ hl)
  have hpos : 0 < p := (Nat.pow_pos (by decide)).trans_le hp
  have hn (n : ℕ) : n ≤ p^(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999*l*steps (B*l) n) := by
    apply (input_lt (l := B*l) (by omega) n).le.trans
    apply le_trans _ (Nat.pow_le_pow_left hp _)
    rw [← pow_mul]
    exact le_of_eq (congrArg (fun a => (2:ℕ)^a) (by ring))
  constructor
  · intro n
    refine ⟨rfl,Nat.succ_pos _,rfl,hn n,?_⟩
    apply (Nat.pow_le_pow_left (dim_power hb hL n) 8).trans
    apply le_trans _ (Nat.pow_le_pow_left hp _)
    rw [← pow_mul,← pow_mul]
    exact le_of_eq (congrArg (fun a => (2:ℕ)^a) (by ring))
  · intro n
    unfold meter38
    positivity
  · intro n
    apply (hn n).trans
    simp only [meter38,← pow_mul]
    exact Nat.pow_le_pow_right hpos (by linarith only [Nat.zero_le (l*steps (B*l) n)])
  · exact fun n => isolation_safe hB hl (Nat.succ_pos _) hp (input_lt (by omega) n).le

theorem meter_le38 (hB : 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ B) (hp : p ≤ 2^(8*B+1)) (l s : ℕ) :
    ((p^l)^181837999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)^s ≤ 2^(1454703999992000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009*(B*l)*s) := by
  simp only [← pow_mul]
  apply (Nat.pow_le_pow_left hp _).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by
    linarith only [Nat.mul_le_mul_right (l*s) hB,Nat.zero_le (l*s)])

theorem power_budget38 {t : ℕ} (h : 2^(799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999992*t) ≤ n+2) :
    (2:ℝ)^(1454703999992000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010*t) ≤ ((n:ℝ)+2)^((1454703999992000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010:ℝ)/799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999992) := by
  have h' : (2:ℝ)^(799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999992*t) ≤ (n:ℝ)+2 := by exact_mod_cast h
  apply le_trans _ (Real.rpow_le_rpow (by positivity) h' (by positivity : (0:ℝ) ≤ 1454703999992000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010/799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999992))
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast]
  apply le_of_eq
  congr 1
  push_cast
  ring

theorem cost_le38 (hb : 799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999992*κ + 10 ≤ b) (hB : 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ B) (hl : 0 < l)
    (hp : p ≤ 2^(8*B+1)) (n : ℕ) :
    ((2^(Lift.dim κ b n)*meter38 p l (steps (B*l)) n : ℕ):ℝ) ≤
      ((2^(1454703999992000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010*(B*l)+4) : ℕ):ℝ) * ((n:ℝ)+2)^((1454703999992000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010:ℝ)/799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999992) := by
  have he : Lift.dim κ b n + 1454703999992000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009*(B*l)*steps (B*l) n ≤
      (1454703999992000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010*(B*l)+4) + 1454703999992000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010*((B*l)*(n.log2 / (799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999992*(B*l)))) := by
    have hd := dim_le hb (Nat.mul_pos (by omega : 0 < B) hl) n
    unfold steps at hd ⊢
    linarith only [hd]
  apply le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (meter_le38 hB hp l (steps (B*l) n))))
  rw [← pow_add]
  apply le_trans (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) he))
  rw [pow_add,Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using power_budget38 (log_budget (B*l) n)

end Boost.Joint.Final
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 1024
open Filter
namespace Boost.Column.V38
open Offset Offset.CountRows Joint Joint.Final
open Boost.Joint.Step (steps short fast)

local notation "MinB" => 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
local notation "ScaleSize" => 799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999992
local notation "MinR" => 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
local notation "HeadWidth" => 63074331773506891910193344675428385420172871367877046157839096435256545393959651517583161208448637934886602968708647443262182919643838033521644086401510955267655422944389668541107216985992366608206395981355054260034352109471757382778277071080900338725388046151521169053662383427600627918707575053288234708058769999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999
local notation "TailWidth" => 36925668226493108089806655324571614579827128632122953842160903564743454606040348482416838791551362065113397031291352556737817080356161966478355913598489044732344577055610331458892783014007633391793604018644945739965647890528242617221722928919099661274611953848478830946337616572399372081292424946711765291941230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
local notation "ProbeWidth" => 36925668226493108089806655324571614579827128632122953842160903564743454606040348482416838791551362065113397031291352556737817080356161966478355913598489044732344577055610331458892783014007633391793604018644945739965647890528242617221722928919099661274611953848478830946337616572399372081292424946711765291941231000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
local notation "BasePower" => 144912331772506891910193344675428385420172871367877046157839096435256545393959651517583161208448637934886602968708647443262182919643838033521644086401510955267655422944389668541107216985992366608206395981355054260034352109471757382778277071080900338725388046151521169053662383427600627918707575053288234708058770000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
local notation "MeterNum" => 1454703999992000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010

def target : ℚ := 90919 / 50000

abbrev Supply (p l : ℕ) [Fact p.Prime] :=
  JointOracle ((Fin (1*l) → ZMod p) × (Fin (HeadWidth*l) → ZMod p))
    (Fin (TailWidth*l) → ZMod p) (Fin (ProbeWidth*l) → ZMod p) ((p^l)^BasePower)

def Available : Prop := ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ᶠ l : ℕ in atTop,
    10^80 ∣ l → Supply p l

theorem isolated_at_scale {p l r g : ℕ} [Fact p.Prime] (hl : 0 < l) (hr : MinR ≤ r)
    (hdet : (2*(8*r)).factorial*g^(2*(8*r)) < p) (oracle : Supply p l) :
    IsolatedCounts p g (spec38 p l) := by
  have hp := (Fact.out : p.Prime).one_lt
  exact @isolated_counts p g (8*r) (1*l) (HeadWidth*l) (TailWidth*l) (ProbeWidth*l)
    ((p^l)^BasePower) _ (spec38 p l) hdet (paired_safe38 hp hl hr hdet)
    (batch_safe38 (by omega)) (by positivity) oracle

theorem one_schedule {κ b B p l r : ℕ} [Fact p.Prime]
    (hb : ScaleSize*κ + 10 ≤ b) (hB : MinB ≤ B) (hl : 0 < l) (hr : MinR ≤ r)
    (hp : 4*2^b < p) (hdet : (2*(8*r)).factorial*(2^b)^(2*(8*r)) < p)
    (hlo : 2^(8*B) ≤ p) (hhi : p ≤ 2^(8*B+1)) (oracle : Supply p l) :
    TimeBound κ target := by
  have iso : IsolatedCounts p (2^b) (spec38 p l) := isolated_at_scale hl hr hdet oracle
  let v := fun u : Interleaved κ => u.val
  have access : Lift.access v (fun u => u.val.env) := Can.id
  have ok := lift_counts (b := b) (by omega) hp iso (short _) (fast _ _)
    (safe38 hb hB hl hlo) access (fun u => u.property)
  refine ⟨Finish.cost κ b (Boost.Joint.Final.meter38 p l (steps (B*l))),ok,
    MeterNum/ScaleSize,by norm_num,?_,2^(MeterNum*(B*l)+4),fun n => Boost.Joint.Final.cost_le38 hb hB hl hhi n⟩
  unfold target
  norm_num

/-- The same eventual joint-oracle hypothesis as Joint.fromJoint suffices
    for the stronger array contract, with the original strict margin. -/
theorem from_available (oracle : Available) (κ : ℕ) : TimeBound κ target := by
  unfold Available at oracle
  obtain ⟨threshold,ht⟩ := eventually_atTop.1 oracle
  let b := ScaleSize*κ + 10
  let r := MinR
  obtain ⟨B,p,hB,hprime,hp,hg,hdet,hlo,hhi⟩ := Joint.Final.choose_prime threshold (2^b)
    ((2*(8*r)).factorial*(2^b)^(2*(8*r)))
  let _ : Fact p.Prime := ⟨hprime⟩
  have horacle := ht p hp
  obtain ⟨l₀,h₀⟩ := eventually_atTop.1 horacle
  let l := 10^80 * (l₀+1)
  have hl : 0 < l := by unfold l; positivity
  have hle : l₀ ≤ l := (Nat.le_succ l₀).trans (Nat.le_mul_of_pos_left _ (by positivity))
  exact one_schedule (κ := κ) (b := b) (r := r) le_rfl hB hl le_rfl hg hdet hlo hhi
    (h₀ l hle (dvd_mul_right _ _))

end Boost.Column.V38

open Filter Boost MinPlusMemory
namespace Boost.Paint.Cost38

theorem supply (placed : Curve.Aim38) : Boost.Column.V38.Available := by
  filter_upwards [eventually_ge_atTop (2^unitSize), eventually_ge_atTop 8,
    eventually_ge_atTop (2^1024)] with p hb hp high
  intro inst
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (2^(1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000+20)*(800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000+1)^2)] with l ht hlg
  intro _
  exact at_size placed p l hp hb ht high hlg

end Boost.Paint.Cost38

namespace MinPlus38

open Boost.Column.V38

theorem fromPrice (placed : Boost.Curve.Aim38) :
    convolution.SolvedInTime (90919 / 50000) := by
  have hr : (1 : ℚ) < target := by unfold target; norm_num
  exact MinPlusWord.reduce hr (MinPlusQueries.at_rate hr (Boost.Column.V38.from_available (Boost.Paint.Cost38.supply placed)))

theorem wordTime_of_price (placed : Boost.Curve.Aim38) :
    MinPlusStatement.WordTime (90919 / 50000) := by
  have h := MinPlusStatement.unpack (by norm_num : (0:ℚ) ≤ 90919 / 50000) (fromPrice placed)
  push_cast at h
  exact h

end MinPlus38

#print axioms MinPlus38.wordTime_of_price
end
