/- Exact, finite cover of the nonnegative three-variable cone. -/
import Submission.MinPlusLocal.Packing
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 5000
set_option Elab.async false
namespace MinPlus38.Cert

theorem combine {z : Cell} {j p q : Nat} {l r : Plan}
    (hp : 0 < p ∧ 0 < q)
    (hl : walk ((z.rot j).fst p q) l = true)
    (hr : walk ((z.rot j).snd p q) r = true) :
    walk z (.cut j p q l r) = true := by
  rw [walk]
  simp only [hl,hr,decide_eq_true hp,Bool.and_true]

private def block1 : Plan := (.tip 0 2)
private theorem block1_ok : walk ⟨⟨0,1,1⟩,⟨1,1,2⟩,⟨1,2,1⟩⟩ block1 = true :=
  by decide +kernel

private def block2 : Plan := (.tip 0 3)
private theorem block2_ok : walk ⟨⟨1,1,2⟩,⟨3,1,4⟩,⟨3,2,3⟩⟩ block2 = true :=
  by decide +kernel

private def block3 : Plan := (.tip 0 5)
private theorem block3_ok : walk ⟨⟨13,4,15⟩,⟨27,6,31⟩,⟨14,3,15⟩⟩ block3 = true :=
  by decide +kernel

private def block4 : Plan := (.cut 2 1 4 (.cut 2 1 1 (.tip 7 6) (.cut 1 2 1 (.tip 0 7) (.tip 7 7))) (.tip 6 6))
private theorem block4_ok : walk ⟨⟨7,1,8⟩,⟨28,5,31⟩,⟨27,6,31⟩⟩ block4 = true :=
  by decide +kernel

private def block5 : Plan := (.cut 2 1 2 (.cut 2 1 2 (.tip 0 7) (.tip 7 7)) (.tip 0 6))
private theorem block5_ok : walk ⟨⟨14,3,15⟩,⟨55,12,61⟩,⟨28,5,31⟩⟩ block5 = true :=
  by decide +kernel

private def block6 : Plan := (.cut 1 1 1 (.tip 0 6) (.cut 1 2 1 (.tip 7 7) (.tip 0 7)))
private theorem block6_ok : walk ⟨⟨55,12,61⟩,⟨27,6,31⟩,⟨28,5,31⟩⟩ block6 = true :=
  by decide +kernel

private def block7 : Plan := .cut 1 2 1 block5 block6
private theorem block7_ok : walk ⟨⟨28,5,31⟩,⟨14,3,15⟩,⟨27,6,31⟩⟩ block7 = true :=
  combine (by decide) block5_ok block6_ok

private def block8 : Plan := .cut 1 2 1 block4 block7
private theorem block8_ok : walk ⟨⟨27,6,31⟩,⟨7,1,8⟩,⟨14,3,15⟩⟩ block8 = true :=
  combine (by decide) block4_ok block7_ok

private def block9 : Plan := .cut 2 1 2 block3 block8
private theorem block9_ok : walk ⟨⟨7,1,8⟩,⟨14,3,15⟩,⟨13,4,15⟩⟩ block9 = true :=
  combine (by decide) block3_ok block8_ok

private def block10 : Plan := (.tip 0 4)
private theorem block10_ok : walk ⟨⟨14,3,15⟩,⟨7,2,7⟩,⟨13,4,15⟩⟩ block10 = true :=
  by decide +kernel

private def block11 : Plan := .cut 2 1 1 block9 block10
private theorem block11_ok : walk ⟨⟨7,2,7⟩,⟨13,4,15⟩,⟨7,1,8⟩⟩ block11 = true :=
  combine (by decide) block9_ok block10_ok

private def block12 : Plan := (.tip 0 5)
private theorem block12_ok : walk ⟨⟨3,1,4⟩,⟨13,3,16⟩,⟨13,4,15⟩⟩ block12 = true :=
  by decide +kernel

private def block13 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 0 7) (.tip 7 7)) (.tip 0 6))
private theorem block13_ok : walk ⟨⟨27,6,31⟩,⟨53,12,63⟩,⟨27,5,32⟩⟩ block13 = true :=
  by decide +kernel

private def block14 : Plan := (.cut 1 2 1 (.tip 0 7) (.cut 1 2 1 (.tip 7 7) (.tip 0 7)))
private theorem block14_ok : walk ⟨⟨53,12,63⟩,⟨13,3,16⟩,⟨27,5,32⟩⟩ block14 = true :=
  by decide +kernel

private def block15 : Plan := .cut 2 1 2 block13 block14
private theorem block15_ok : walk ⟨⟨13,3,16⟩,⟨27,5,32⟩,⟨27,6,31⟩⟩ block15 = true :=
  combine (by decide) block13_ok block14_ok

private def block16 : Plan := (.cut 1 4 1 (.tip 6 6) (.cut 1 1 1 (.cut 2 1 2 (.tip 7 7) (.tip 0 7)) (.tip 7 6)))
private theorem block16_ok : walk ⟨⟨27,5,32⟩,⟨7,1,8⟩,⟨27,6,31⟩⟩ block16 = true :=
  by decide +kernel

private def block17 : Plan := .cut 2 1 2 block15 block16
private theorem block17_ok : walk ⟨⟨7,1,8⟩,⟨27,6,31⟩,⟨13,3,16⟩⟩ block17 = true :=
  combine (by decide) block15_ok block16_ok

private def block18 : Plan := (.tip 0 5)
private theorem block18_ok : walk ⟨⟨27,6,31⟩,⟨13,4,15⟩,⟨13,3,16⟩⟩ block18 = true :=
  by decide +kernel

private def block19 : Plan := .cut 1 2 1 block17 block18
private theorem block19_ok : walk ⟨⟨13,3,16⟩,⟨7,1,8⟩,⟨13,4,15⟩⟩ block19 = true :=
  combine (by decide) block17_ok block18_ok

private def block20 : Plan := .cut 1 2 1 block12 block19
private theorem block20_ok : walk ⟨⟨13,4,15⟩,⟨3,1,4⟩,⟨7,1,8⟩⟩ block20 = true :=
  combine (by decide) block12_ok block19_ok

private def block21 : Plan := .cut 2 1 2 block11 block20
private theorem block21_ok : walk ⟨⟨3,1,4⟩,⟨7,1,8⟩,⟨7,2,7⟩⟩ block21 = true :=
  combine (by decide) block11_ok block20_ok

private def block22 : Plan := (.cut 2 1 2 (.cut 2 1 1 (.tip 11 7) (.tip 4 7)) (.tip 11 7))
private theorem block22_ok : walk ⟨⟨30,3,31⟩,⟨59,7,62⟩,⟨59,6,63⟩⟩ block22 = true :=
  by decide +kernel

private def block23 : Plan := (.cut 2 1 2 (.cut 2 1 2 (.tip 10 8) (.tip 11 8)) (.tip 10 7))
private theorem block23_ok : walk ⟨⟨29,4,31⟩,⟨117,14,125⟩,⟨59,7,62⟩⟩ block23 = true :=
  by decide +kernel

private def block24 : Plan := (.cut 1 1 1 (.tip 10 7) (.cut 1 2 1 (.tip 11 8) (.tip 10 8)))
private theorem block24_ok : walk ⟨⟨117,14,125⟩,⟨59,6,63⟩,⟨59,7,62⟩⟩ block24 = true :=
  by decide +kernel

private def block25 : Plan := .cut 1 2 1 block23 block24
private theorem block25_ok : walk ⟨⟨59,7,62⟩,⟨29,4,31⟩,⟨59,6,63⟩⟩ block25 = true :=
  combine (by decide) block23_ok block24_ok

private def block26 : Plan := .cut 2 1 1 block22 block25
private theorem block26_ok : walk ⟨⟨29,4,31⟩,⟨59,6,63⟩,⟨30,3,31⟩⟩ block26 = true :=
  combine (by decide) block22_ok block25_ok

private def block27 : Plan := (.tip 5 6)
private theorem block27_ok : walk ⟨⟨59,6,63⟩,⟨15,1,16⟩,⟨30,3,31⟩⟩ block27 = true :=
  by decide +kernel

private def block28 : Plan := .cut 2 1 2 block26 block27
private theorem block28_ok : walk ⟨⟨15,1,16⟩,⟨30,3,31⟩,⟨29,4,31⟩⟩ block28 = true :=
  combine (by decide) block26_ok block27_ok

private def block29 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 17 10) (.cut 1 2 1 (.cut 2 1 4 (.tip 17 11) (.tip 20 11)) (.tip 17 10))) (.tip 17 9))
private theorem block29_ok : walk ⟨⟨239,28,245⟩,⟨477,58,489⟩,⟨238,29,245⟩⟩ block29 = true :=
  by decide +kernel

private def block30 : Plan := (.cut 1 2 1 (.tip 17 9) (.cut 1 2 1 (.cut 2 1 2 (.tip 17 10) (.cut 1 4 1 (.tip 20 11) (.tip 17 11))) (.tip 17 10)))
private theorem block30_ok : walk ⟨⟨477,58,489⟩,⟨119,15,122⟩,⟨238,29,245⟩⟩ block30 = true :=
  by decide +kernel

private def block31 : Plan := .cut 2 1 2 block29 block30
private theorem block31_ok : walk ⟨⟨119,15,122⟩,⟨238,29,245⟩,⟨239,28,245⟩⟩ block31 = true :=
  combine (by decide) block29_ok block30_ok

private def block32 : Plan := (.tip 20 9)
private theorem block32_ok : walk ⟨⟨119,14,123⟩,⟨477,56,491⟩,⟨238,29,245⟩⟩ block32 = true :=
  by decide +kernel

private def block33 : Plan := (.cut 2 1 2 (.cut 2 1 1 (.tip 17 10) (.cut 1 2 1 (.tip 20 11) (.tip 17 11))) (.tip 17 10))
private theorem block33_ok : walk ⟨⟨239,28,245⟩,⟨477,57,490⟩,⟨477,56,491⟩⟩ block33 = true :=
  by decide +kernel

private def block34 : Plan := (.cut 2 1 2 (.cut 2 1 2 (.tip 20 11) (.tip 17 11)) (.tip 20 10))
private theorem block34_ok : walk ⟨⟨238,29,245⟩,⟨953,114,981⟩,⟨477,57,490⟩⟩ block34 = true :=
  by decide +kernel

private def block35 : Plan := (.cut 1 1 1 (.tip 20 10) (.cut 1 2 1 (.tip 17 11) (.tip 20 11)))
private theorem block35_ok : walk ⟨⟨953,114,981⟩,⟨477,56,491⟩,⟨477,57,490⟩⟩ block35 = true :=
  by decide +kernel

private def block36 : Plan := .cut 1 2 1 block34 block35
private theorem block36_ok : walk ⟨⟨477,57,490⟩,⟨238,29,245⟩,⟨477,56,491⟩⟩ block36 = true :=
  combine (by decide) block34_ok block35_ok

private def block37 : Plan := .cut 1 1 1 block33 block36
private theorem block37_ok : walk ⟨⟨477,56,491⟩,⟨239,28,245⟩,⟨238,29,245⟩⟩ block37 = true :=
  combine (by decide) block33_ok block36_ok

private def block38 : Plan := .cut 1 2 1 block32 block37
private theorem block38_ok : walk ⟨⟨238,29,245⟩,⟨119,14,123⟩,⟨239,28,245⟩⟩ block38 = true :=
  combine (by decide) block32_ok block37_ok

private def block39 : Plan := .cut 2 1 1 block31 block38
private theorem block39_ok : walk ⟨⟨119,14,123⟩,⟨239,28,245⟩,⟨119,15,122⟩⟩ block39 = true :=
  combine (by decide) block31_ok block38_ok

private def block40 : Plan := (.tip 17 8)
private theorem block40_ok : walk ⟨⟨239,28,245⟩,⟨60,7,61⟩,⟨119,15,122⟩⟩ block40 = true :=
  by decide +kernel

private def block41 : Plan := .cut 2 1 2 block39 block40
private theorem block41_ok : walk ⟨⟨60,7,61⟩,⟨119,15,122⟩,⟨119,14,123⟩⟩ block41 = true :=
  combine (by decide) block39_ok block40_ok

private def block42 : Plan := (.tip 20 9)
private theorem block42_ok : walk ⟨⟨237,30,245⟩,⟨475,60,489⟩,⟨237,31,244⟩⟩ block42 = true :=
  by decide +kernel

private def block43 : Plan := (.cut 2 1 4 (.cut 2 1 1 (.tip 17 10) (.cut 1 2 1 (.tip 20 11) (.tip 17 11))) (.tip 17 10))
private theorem block43_ok : walk ⟨⟨119,15,122⟩,⟨475,61,488⟩,⟨475,60,489⟩⟩ block43 = true :=
  by decide +kernel

private def block44 : Plan := (.cut 2 1 2 (.cut 2 1 2 (.tip 20 11) (.tip 17 11)) (.tip 20 10))
private theorem block44_ok : walk ⟨⟨237,31,244⟩,⟨949,122,977⟩,⟨475,61,488⟩⟩ block44 = true :=
  by decide +kernel

private def block45 : Plan := (.cut 1 1 1 (.tip 20 10) (.cut 1 2 1 (.tip 17 11) (.tip 20 11)))
private theorem block45_ok : walk ⟨⟨949,122,977⟩,⟨475,60,489⟩,⟨475,61,488⟩⟩ block45 = true :=
  by decide +kernel

private def block46 : Plan := .cut 1 2 1 block44 block45
private theorem block46_ok : walk ⟨⟨475,61,488⟩,⟨237,31,244⟩,⟨475,60,489⟩⟩ block46 = true :=
  combine (by decide) block44_ok block45_ok

private def block47 : Plan := .cut 1 2 1 block43 block46
private theorem block47_ok : walk ⟨⟨475,60,489⟩,⟨119,15,122⟩,⟨237,31,244⟩⟩ block47 = true :=
  combine (by decide) block43_ok block46_ok

private def block48 : Plan := .cut 2 1 2 block42 block47
private theorem block48_ok : walk ⟨⟨119,15,122⟩,⟨237,31,244⟩,⟨237,30,245⟩⟩ block48 = true :=
  combine (by decide) block42_ok block47_ok

private def block49 : Plan := (.tip 20 8)
private theorem block49_ok : walk ⟨⟨237,31,244⟩,⟨59,8,61⟩,⟨237,30,245⟩⟩ block49 = true :=
  by decide +kernel

private def block50 : Plan := .cut 2 1 2 block48 block49
private theorem block50_ok : walk ⟨⟨59,8,61⟩,⟨237,30,245⟩,⟨119,15,122⟩⟩ block50 = true :=
  combine (by decide) block48_ok block49_ok

private def block51 : Plan := (.tip 20 8)
private theorem block51_ok : walk ⟨⟨119,14,123⟩,⟨238,29,245⟩,⟨237,30,245⟩⟩ block51 = true :=
  by decide +kernel

private def block52 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 20 11) (.tip 17 11)) (.tip 20 10))
private theorem block52_ok : walk ⟨⟨475,60,489⟩,⟨951,118,979⟩,⟨476,59,489⟩⟩ block52 = true :=
  by decide +kernel

private def block53 : Plan := (.cut 1 2 1 (.tip 20 10) (.cut 1 2 1 (.tip 17 11) (.tip 20 11)))
private theorem block53_ok : walk ⟨⟨951,118,979⟩,⟨238,29,245⟩,⟨476,59,489⟩⟩ block53 = true :=
  by decide +kernel

private def block54 : Plan := .cut 2 1 2 block52 block53
private theorem block54_ok : walk ⟨⟨238,29,245⟩,⟨476,59,489⟩,⟨475,60,489⟩⟩ block54 = true :=
  combine (by decide) block52_ok block53_ok

private def block55 : Plan := (.cut 1 4 1 (.tip 17 10) (.cut 1 1 1 (.cut 2 1 2 (.tip 17 11) (.tip 20 11)) (.tip 17 10)))
private theorem block55_ok : walk ⟨⟨476,59,489⟩,⟨119,15,122⟩,⟨475,60,489⟩⟩ block55 = true :=
  by decide +kernel

private def block56 : Plan := .cut 2 1 2 block54 block55
private theorem block56_ok : walk ⟨⟨119,15,122⟩,⟨475,60,489⟩,⟨238,29,245⟩⟩ block56 = true :=
  combine (by decide) block54_ok block55_ok

private def block57 : Plan := (.tip 20 9)
private theorem block57_ok : walk ⟨⟨475,60,489⟩,⟨237,30,245⟩,⟨238,29,245⟩⟩ block57 = true :=
  by decide +kernel

private def block58 : Plan := .cut 1 2 1 block56 block57
private theorem block58_ok : walk ⟨⟨238,29,245⟩,⟨119,15,122⟩,⟨237,30,245⟩⟩ block58 = true :=
  combine (by decide) block56_ok block57_ok

private def block59 : Plan := .cut 1 1 1 block51 block58
private theorem block59_ok : walk ⟨⟨237,30,245⟩,⟨119,14,123⟩,⟨119,15,122⟩⟩ block59 = true :=
  combine (by decide) block51_ok block58_ok

private def block60 : Plan := .cut 1 2 1 block50 block59
private theorem block60_ok : walk ⟨⟨119,15,122⟩,⟨59,8,61⟩,⟨119,14,123⟩⟩ block60 = true :=
  combine (by decide) block50_ok block59_ok

private def block61 : Plan := .cut 2 1 1 block41 block60
private theorem block61_ok : walk ⟨⟨59,8,61⟩,⟨119,14,123⟩,⟨60,7,61⟩⟩ block61 = true :=
  combine (by decide) block41_ok block60_ok

private def block62 : Plan := (.cut 2 1 4 (.cut 2 1 1 (.tip 2 8) (.cut 1 2 1 (.tip 20 9) (.tip 2 9))) (.tip 4 8))
private theorem block62_ok : walk ⟨⟨30,3,31⟩,⟨120,13,123⟩,⟨119,14,123⟩⟩ block62 = true :=
  by decide +kernel

private def block63 : Plan := (.cut 2 1 2 (.cut 2 1 2 (.tip 17 9) (.cut 1 2 1 (.tip 2 9) (.cut 1 2 1 (.tip 1 10) (.tip 2 10)))) (.tip 17 8))
private theorem block63_ok : walk ⟨⟨60,7,61⟩,⟨239,28,245⟩,⟨120,13,123⟩⟩ block63 = true :=
  by decide +kernel

private def block64 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 20 11) (.tip 17 11)) (.tip 20 10))
private theorem block64_ok : walk ⟨⟨477,56,491⟩,⟨955,110,983⟩,⟨478,55,491⟩⟩ block64 = true :=
  by decide +kernel

private def block65 : Plan := (.cut 1 2 1 (.tip 20 10) (.cut 1 2 1 (.tip 17 11) (.tip 20 11)))
private theorem block65_ok : walk ⟨⟨955,110,983⟩,⟨239,27,246⟩,⟨478,55,491⟩⟩ block65 = true :=
  by decide +kernel

private def block66 : Plan := .cut 2 1 2 block64 block65
private theorem block66_ok : walk ⟨⟨239,27,246⟩,⟨478,55,491⟩,⟨477,56,491⟩⟩ block66 = true :=
  combine (by decide) block64_ok block65_ok

private def block67 : Plan := (.cut 1 2 1 (.tip 17 10) (.cut 1 1 1 (.cut 2 1 2 (.tip 17 11) (.tip 20 11)) (.tip 17 10)))
private theorem block67_ok : walk ⟨⟨478,55,491⟩,⟨239,28,245⟩,⟨477,56,491⟩⟩ block67 = true :=
  by decide +kernel

private def block68 : Plan := .cut 2 1 1 block66 block67
private theorem block68_ok : walk ⟨⟨239,28,245⟩,⟨477,56,491⟩,⟨239,27,246⟩⟩ block68 = true :=
  combine (by decide) block66_ok block67_ok

private def block69 : Plan := (.tip 20 9)
private theorem block69_ok : walk ⟨⟨477,56,491⟩,⟨119,14,123⟩,⟨239,27,246⟩⟩ block69 = true :=
  by decide +kernel

private def block70 : Plan := .cut 2 1 2 block68 block69
private theorem block70_ok : walk ⟨⟨119,14,123⟩,⟨239,27,246⟩,⟨239,28,245⟩⟩ block70 = true :=
  combine (by decide) block68_ok block69_ok

private def block71 : Plan := (.tip 2 9)
private theorem block71_ok : walk ⟨⟨120,13,123⟩,⟨479,54,491⟩,⟨239,27,246⟩⟩ block71 = true :=
  by decide +kernel

private def block72 : Plan := (.cut 1 1 1 (.tip 17 9) (.cut 1 2 1 (.cut 2 1 2 (.tip 17 10) (.cut 1 4 1 (.tip 20 11) (.tip 17 11))) (.tip 17 10)))
private theorem block72_ok : walk ⟨⟨479,54,491⟩,⟨239,28,245⟩,⟨239,27,246⟩⟩ block72 = true :=
  by decide +kernel

private def block73 : Plan := .cut 1 2 1 block71 block72
private theorem block73_ok : walk ⟨⟨239,27,246⟩,⟨120,13,123⟩,⟨239,28,245⟩⟩ block73 = true :=
  combine (by decide) block71_ok block72_ok

private def block74 : Plan := .cut 1 1 1 block70 block73
private theorem block74_ok : walk ⟨⟨239,28,245⟩,⟨119,14,123⟩,⟨120,13,123⟩⟩ block74 = true :=
  combine (by decide) block70_ok block73_ok

private def block75 : Plan := .cut 1 2 1 block63 block74
private theorem block75_ok : walk ⟨⟨120,13,123⟩,⟨60,7,61⟩,⟨119,14,123⟩⟩ block75 = true :=
  combine (by decide) block63_ok block74_ok

private def block76 : Plan := .cut 1 2 1 block62 block75
private theorem block76_ok : walk ⟨⟨119,14,123⟩,⟨30,3,31⟩,⟨60,7,61⟩⟩ block76 = true :=
  combine (by decide) block62_ok block75_ok

private def block77 : Plan := .cut 2 1 2 block61 block76
private theorem block77_ok : walk ⟨⟨30,3,31⟩,⟨60,7,61⟩,⟨59,8,61⟩⟩ block77 = true :=
  combine (by decide) block61_ok block76_ok

private def block78 : Plan := (.tip 16 9)
private theorem block78_ok : walk ⟨⟨239,30,243⟩,⟨479,60,485⟩,⟨239,31,242⟩⟩ block78 = true :=
  by decide +kernel

private def block79 : Plan := (.cut 1 2 1 (.cut 2 1 4 (.tip 16 10) (.cut 1 4 1 (.cut 2 1 8 (.tip 16 11) (.tip 15 11)) (.tip 16 10))) (.tip 16 9))
private theorem block79_ok : walk ⟨⟨479,60,485⟩,⟨120,15,121⟩,⟨239,31,242⟩⟩ block79 = true :=
  by decide +kernel

private def block80 : Plan := .cut 2 1 2 block78 block79
private theorem block80_ok : walk ⟨⟨120,15,121⟩,⟨239,31,242⟩,⟨239,30,243⟩⟩ block80 = true :=
  combine (by decide) block78_ok block79_ok

private def block81 : Plan := (.tip 16 8)
private theorem block81_ok : walk ⟨⟨239,31,242⟩,⟨119,16,121⟩,⟨239,30,243⟩⟩ block81 = true :=
  by decide +kernel

private def block82 : Plan := .cut 2 1 1 block80 block81
private theorem block82_ok : walk ⟨⟨119,16,121⟩,⟨239,30,243⟩,⟨120,15,121⟩⟩ block82 = true :=
  combine (by decide) block80_ok block81_ok

private def block83 : Plan := (.tip 16 8)
private theorem block83_ok : walk ⟨⟨60,7,61⟩,⟨240,29,243⟩,⟨239,30,243⟩⟩ block83 = true :=
  by decide +kernel

private def block84 : Plan := (.cut 2 1 2 (.tip 16 9) (.cut 1 4 1 (.cut 2 1 4 (.tip 16 10) (.cut 1 8 1 (.tip 15 11) (.tip 16 11))) (.tip 16 10)))
private theorem block84_ok : walk ⟨⟨120,15,121⟩,⟨479,60,485⟩,⟨240,29,243⟩⟩ block84 = true :=
  by decide +kernel

private def block85 : Plan := (.tip 16 9)
private theorem block85_ok : walk ⟨⟨479,60,485⟩,⟨239,30,243⟩,⟨240,29,243⟩⟩ block85 = true :=
  by decide +kernel

private def block86 : Plan := .cut 1 2 1 block84 block85
private theorem block86_ok : walk ⟨⟨240,29,243⟩,⟨120,15,121⟩,⟨239,30,243⟩⟩ block86 = true :=
  combine (by decide) block84_ok block85_ok

private def block87 : Plan := .cut 1 2 1 block83 block86
private theorem block87_ok : walk ⟨⟨239,30,243⟩,⟨60,7,61⟩,⟨120,15,121⟩⟩ block87 = true :=
  combine (by decide) block83_ok block86_ok

private def block88 : Plan := .cut 2 1 2 block82 block87
private theorem block88_ok : walk ⟨⟨60,7,61⟩,⟨120,15,121⟩,⟨119,16,121⟩⟩ block88 = true :=
  combine (by decide) block82_ok block87_ok

private def block89 : Plan := (.tip 15 8)
private theorem block89_ok : walk ⟨⟨15,2,15⟩,⟨239,32,241⟩,⟨120,15,121⟩⟩ block89 = true :=
  by decide +kernel

private def block90 : Plan := (.tip 16 9)
private theorem block90_ok : walk ⟨⟨239,31,242⟩,⟨478,63,483⟩,⟨477,64,483⟩⟩ block90 = true :=
  by decide +kernel

private def block91 : Plan := (.cut 1 2 1 (.cut 2 1 2 (.tip 16 10) (.cut 1 4 1 (.cut 2 1 4 (.tip 16 11) (.tip 1 11)) (.tip 16 11))) (.tip 16 10))
private theorem block91_ok : walk ⟨⟨478,63,483⟩,⟨239,32,241⟩,⟨477,64,483⟩⟩ block91 = true :=
  by decide +kernel

private def block92 : Plan := .cut 2 1 1 block90 block91
private theorem block92_ok : walk ⟨⟨239,32,241⟩,⟨477,64,483⟩,⟨239,31,242⟩⟩ block92 = true :=
  combine (by decide) block90_ok block91_ok

private def block93 : Plan := (.tip 16 9)
private theorem block93_ok : walk ⟨⟨477,64,483⟩,⟨119,16,121⟩,⟨239,31,242⟩⟩ block93 = true :=
  by decide +kernel

private def block94 : Plan := .cut 2 1 2 block92 block93
private theorem block94_ok : walk ⟨⟨119,16,121⟩,⟨239,31,242⟩,⟨239,32,241⟩⟩ block94 = true :=
  combine (by decide) block92_ok block93_ok

private def block95 : Plan := (.cut 2 1 2 (.cut 2 1 1 (.tip 16 10) (.cut 1 2 1 (.tip 15 11) (.tip 16 11))) (.tip 16 10))
private theorem block95_ok : walk ⟨⟨239,31,242⟩,⟨479,61,484⟩,⟨479,62,483⟩⟩ block95 = true :=
  by decide +kernel

private def block96 : Plan := (.cut 2 1 4 (.cut 2 1 2 (.tip 15 11) (.tip 16 11)) (.tip 15 10))
private theorem block96_ok : walk ⟨⟨120,15,121⟩,⟨959,122,967⟩,⟨479,61,484⟩⟩ block96 = true :=
  by decide +kernel

private def block97 : Plan := (.cut 1 1 1 (.tip 15 10) (.cut 1 2 1 (.tip 16 11) (.tip 15 11)))
private theorem block97_ok : walk ⟨⟨959,122,967⟩,⟨479,62,483⟩,⟨479,61,484⟩⟩ block97 = true :=
  by decide +kernel

private def block98 : Plan := .cut 1 4 1 block96 block97
private theorem block98_ok : walk ⟨⟨479,61,484⟩,⟨120,15,121⟩,⟨479,62,483⟩⟩ block98 = true :=
  combine (by decide) block96_ok block97_ok

private def block99 : Plan := .cut 2 1 2 block95 block98
private theorem block99_ok : walk ⟨⟨120,15,121⟩,⟨479,62,483⟩,⟨239,31,242⟩⟩ block99 = true :=
  combine (by decide) block95_ok block98_ok

private def block100 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 15 11) (.tip 16 11)) (.tip 15 10))
private theorem block100_ok : walk ⟨⟨479,62,483⟩,⟨957,126,965⟩,⟨478,63,483⟩⟩ block100 = true :=
  by decide +kernel

private def block101 : Plan := (.cut 1 2 1 (.tip 15 10) (.cut 1 2 1 (.tip 16 11) (.tip 15 11)))
private theorem block101_ok : walk ⟨⟨957,126,965⟩,⟨239,32,241⟩,⟨478,63,483⟩⟩ block101 = true :=
  by decide +kernel

private def block102 : Plan := .cut 2 1 2 block100 block101
private theorem block102_ok : walk ⟨⟨239,32,241⟩,⟨478,63,483⟩,⟨479,62,483⟩⟩ block102 = true :=
  combine (by decide) block100_ok block101_ok

private def block103 : Plan := (.cut 1 2 1 (.tip 16 10) (.cut 1 1 1 (.cut 2 1 2 (.tip 16 11) (.tip 15 11)) (.tip 16 10)))
private theorem block103_ok : walk ⟨⟨478,63,483⟩,⟨239,31,242⟩,⟨479,62,483⟩⟩ block103 = true :=
  by decide +kernel

private def block104 : Plan := .cut 1 1 1 block102 block103
private theorem block104_ok : walk ⟨⟨479,62,483⟩,⟨239,32,241⟩,⟨239,31,242⟩⟩ block104 = true :=
  combine (by decide) block102_ok block103_ok

private def block105 : Plan := .cut 1 2 1 block99 block104
private theorem block105_ok : walk ⟨⟨239,31,242⟩,⟨120,15,121⟩,⟨239,32,241⟩⟩ block105 = true :=
  combine (by decide) block99_ok block104_ok

private def block106 : Plan := .cut 1 1 1 block94 block105
private theorem block106_ok : walk ⟨⟨239,32,241⟩,⟨119,16,121⟩,⟨120,15,121⟩⟩ block106 = true :=
  combine (by decide) block94_ok block105_ok

private def block107 : Plan := .cut 1 8 1 block89 block106
private theorem block107_ok : walk ⟨⟨120,15,121⟩,⟨15,2,15⟩,⟨119,16,121⟩⟩ block107 = true :=
  combine (by decide) block89_ok block106_ok

private def block108 : Plan := .cut 2 1 4 block88 block107
private theorem block108_ok : walk ⟨⟨15,2,15⟩,⟨119,16,121⟩,⟨60,7,61⟩⟩ block108 = true :=
  combine (by decide) block88_ok block107_ok

private def block109 : Plan := (.tip 17 8)
private theorem block109_ok : walk ⟨⟨119,16,121⟩,⟨237,32,243⟩,⟨119,15,122⟩⟩ block109 = true :=
  by decide +kernel

private def block110 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 20 11) (.tip 17 11)) (.tip 20 10))
private theorem block110_ok : walk ⟨⟨473,64,487⟩,⟨947,126,975⟩,⟨474,63,487⟩⟩ block110 = true :=
  by decide +kernel

private def block111 : Plan := (.cut 1 2 1 (.tip 20 10) (.cut 1 2 1 (.tip 17 11) (.tip 20 11)))
private theorem block111_ok : walk ⟨⟨947,126,975⟩,⟨237,31,244⟩,⟨474,63,487⟩⟩ block111 = true :=
  by decide +kernel

private def block112 : Plan := .cut 2 1 2 block110 block111
private theorem block112_ok : walk ⟨⟨237,31,244⟩,⟨474,63,487⟩,⟨473,64,487⟩⟩ block112 = true :=
  combine (by decide) block110_ok block111_ok

private def block113 : Plan := (.cut 1 2 1 (.tip 17 10) (.cut 1 1 1 (.tip 2 10) (.tip 17 10)))
private theorem block113_ok : walk ⟨⟨474,63,487⟩,⟨237,32,243⟩,⟨473,64,487⟩⟩ block113 = true :=
  by decide +kernel

private def block114 : Plan := .cut 2 1 1 block112 block113
private theorem block114_ok : walk ⟨⟨237,32,243⟩,⟨473,64,487⟩,⟨237,31,244⟩⟩ block114 = true :=
  combine (by decide) block112_ok block113_ok

private def block115 : Plan := (.tip 20 9)
private theorem block115_ok : walk ⟨⟨473,64,487⟩,⟨59,8,61⟩,⟨237,31,244⟩⟩ block115 = true :=
  by decide +kernel

private def block116 : Plan := .cut 2 1 4 block114 block115
private theorem block116_ok : walk ⟨⟨59,8,61⟩,⟨237,31,244⟩,⟨237,32,243⟩⟩ block116 = true :=
  combine (by decide) block114_ok block115_ok

private def block117 : Plan := (.cut 2 1 2 (.cut 2 1 2 (.tip 17 10) (.cut 1 2 1 (.cut 2 1 4 (.tip 17 11) (.tip 20 11)) (.tip 17 10))) (.tip 17 9))
private theorem block117_ok : walk ⟨⟨119,15,122⟩,⟨475,62,487⟩,⟨237,31,244⟩⟩ block117 = true :=
  by decide +kernel

private def block118 : Plan := (.cut 1 1 1 (.tip 17 9) (.cut 1 2 1 (.cut 2 1 2 (.tip 17 10) (.cut 1 4 1 (.tip 20 11) (.tip 17 11))) (.tip 17 10)))
private theorem block118_ok : walk ⟨⟨475,62,487⟩,⟨237,32,243⟩,⟨237,31,244⟩⟩ block118 = true :=
  by decide +kernel

private def block119 : Plan := .cut 1 2 1 block117 block118
private theorem block119_ok : walk ⟨⟨237,31,244⟩,⟨119,15,122⟩,⟨237,32,243⟩⟩ block119 = true :=
  combine (by decide) block117_ok block118_ok

private def block120 : Plan := .cut 1 2 1 block116 block119
private theorem block120_ok : walk ⟨⟨237,32,243⟩,⟨59,8,61⟩,⟨119,15,122⟩⟩ block120 = true :=
  combine (by decide) block116_ok block119_ok

private def block121 : Plan := .cut 2 1 2 block109 block120
private theorem block121_ok : walk ⟨⟨59,8,61⟩,⟨119,15,122⟩,⟨119,16,121⟩⟩ block121 = true :=
  combine (by decide) block109_ok block120_ok

private def block122 : Plan := (.tip 17 7)
private theorem block122_ok : walk ⟨⟨119,15,122⟩,⟨60,7,61⟩,⟨119,16,121⟩⟩ block122 = true :=
  by decide +kernel

private def block123 : Plan := .cut 1 1 1 block121 block122
private theorem block123_ok : walk ⟨⟨119,16,121⟩,⟨59,8,61⟩,⟨60,7,61⟩⟩ block123 = true :=
  combine (by decide) block121_ok block122_ok

private def block124 : Plan := .cut 1 4 1 block108 block123
private theorem block124_ok : walk ⟨⟨60,7,61⟩,⟨15,2,15⟩,⟨59,8,61⟩⟩ block124 = true :=
  combine (by decide) block108_ok block123_ok

private def block125 : Plan := .cut 2 1 2 block77 block124
private theorem block125_ok : walk ⟨⟨15,2,15⟩,⟨59,8,61⟩,⟨30,3,31⟩⟩ block125 = true :=
  combine (by decide) block77_ok block124_ok

private def block126 : Plan := (.cut 2 1 2 (.cut 2 1 1 (.tip 21 7) (.cut 1 2 1 (.tip 20 8) (.tip 21 8))) (.tip 11 7))
private theorem block126_ok : walk ⟨⟨29,4,31⟩,⟨59,7,62⟩,⟨59,8,61⟩⟩ block126 = true :=
  by decide +kernel

private def block127 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 20 9) (.tip 11 9)) (.tip 20 8))
private theorem block127_ok : walk ⟨⟨119,14,123⟩,⟨237,28,247⟩,⟨119,13,124⟩⟩ block127 = true :=
  by decide +kernel

private def block128 : Plan := (.cut 2 1 1 (.tip 11 9) (.cut 1 2 1 (.cut 2 1 2 (.tip 21 10) (.cut 1 4 1 (.tip 20 11) (.tip 21 11))) (.tip 21 10)))
private theorem block128_ok : walk ⟨⟨237,28,247⟩,⟨473,56,495⟩,⟨237,27,248⟩⟩ block128 = true :=
  by decide +kernel

private def block129 : Plan := (.tip 11 9)
private theorem block129_ok : walk ⟨⟨473,56,495⟩,⟨59,7,62⟩,⟨237,27,248⟩⟩ block129 = true :=
  by decide +kernel

private def block130 : Plan := .cut 2 1 4 block128 block129
private theorem block130_ok : walk ⟨⟨59,7,62⟩,⟨237,27,248⟩,⟨237,28,247⟩⟩ block130 = true :=
  combine (by decide) block128_ok block129_ok

private def block131 : Plan := (.tip 11 9)
private theorem block131_ok : walk ⟨⟨119,13,124⟩,⟨475,54,495⟩,⟨237,27,248⟩⟩ block131 = true :=
  by decide +kernel

private def block132 : Plan := (.cut 1 1 1 (.cut 2 1 2 (.tip 11 10) (.cut 1 2 1 (.tip 20 10) (.cut 1 2 1 (.tip 21 11) (.tip 20 11)))) (.tip 11 9))
private theorem block132_ok : walk ⟨⟨475,54,495⟩,⟨237,28,247⟩,⟨237,27,248⟩⟩ block132 = true :=
  by decide +kernel

private def block133 : Plan := .cut 1 2 1 block131 block132
private theorem block133_ok : walk ⟨⟨237,27,248⟩,⟨119,13,124⟩,⟨237,28,247⟩⟩ block133 = true :=
  combine (by decide) block131_ok block132_ok

private def block134 : Plan := .cut 1 2 1 block130 block133
private theorem block134_ok : walk ⟨⟨237,28,247⟩,⟨59,7,62⟩,⟨119,13,124⟩⟩ block134 = true :=
  combine (by decide) block130_ok block133_ok

private def block135 : Plan := .cut 2 1 2 block127 block134
private theorem block135_ok : walk ⟨⟨59,7,62⟩,⟨119,13,124⟩,⟨119,14,123⟩⟩ block135 = true :=
  combine (by decide) block127_ok block134_ok

private def block136 : Plan := (.cut 1 4 1 (.tip 4 8) (.cut 1 1 1 (.cut 2 1 2 (.tip 2 9) (.tip 20 9)) (.tip 11 8)))
private theorem block136_ok : walk ⟨⟨119,13,124⟩,⟨30,3,31⟩,⟨119,14,123⟩⟩ block136 = true :=
  by decide +kernel

private def block137 : Plan := .cut 2 1 2 block135 block136
private theorem block137_ok : walk ⟨⟨30,3,31⟩,⟨119,14,123⟩,⟨59,7,62⟩⟩ block137 = true :=
  combine (by decide) block135_ok block136_ok

private def block138 : Plan := (.tip 20 7)
private theorem block138_ok : walk ⟨⟨59,8,61⟩,⟨118,15,123⟩,⟨119,14,123⟩⟩ block138 = true :=
  by decide +kernel

private def block139 : Plan := (.cut 2 1 1 (.tip 21 10) (.cut 1 2 1 (.cut 2 1 2 (.tip 21 11) (.cut 1 4 1 (.tip 20 12) (.tip 21 12))) (.tip 21 11)))
private theorem block139_ok : walk ⟨⟨473,58,493⟩,⟨945,116,987⟩,⟨473,57,494⟩⟩ block139 = true :=
  by decide +kernel

private def block140 : Plan := (.tip 21 10)
private theorem block140_ok : walk ⟨⟨945,116,987⟩,⟨236,29,247⟩,⟨473,57,494⟩⟩ block140 = true :=
  by decide +kernel

private def block141 : Plan := .cut 2 1 2 block139 block140
private theorem block141_ok : walk ⟨⟨236,29,247⟩,⟨473,57,494⟩,⟨473,58,493⟩⟩ block141 = true :=
  combine (by decide) block139_ok block140_ok

private def block142 : Plan := (.cut 2 1 2 (.cut 2 1 2 (.tip 20 11) (.tip 21 11)) (.tip 20 10))
private theorem block142_ok : walk ⟨⟨237,28,247⟩,⟨947,114,987⟩,⟨473,57,494⟩⟩ block142 = true :=
  by decide +kernel

private def block143 : Plan := (.cut 1 1 1 (.tip 20 10) (.cut 1 2 1 (.tip 21 11) (.tip 20 11)))
private theorem block143_ok : walk ⟨⟨947,114,987⟩,⟨473,58,493⟩,⟨473,57,494⟩⟩ block143 = true :=
  by decide +kernel

private def block144 : Plan := .cut 1 2 1 block142 block143
private theorem block144_ok : walk ⟨⟨473,57,494⟩,⟨237,28,247⟩,⟨473,58,493⟩⟩ block144 = true :=
  combine (by decide) block142_ok block143_ok

private def block145 : Plan := .cut 2 1 1 block141 block144
private theorem block145_ok : walk ⟨⟨237,28,247⟩,⟨473,58,493⟩,⟨236,29,247⟩⟩ block145 = true :=
  combine (by decide) block141_ok block144_ok

private def block146 : Plan := (.tip 21 10)
private theorem block146_ok : walk ⟨⟨472,59,493⟩,⟨945,117,986⟩,⟨945,118,985⟩⟩ block146 = true :=
  by decide +kernel

private def block147 : Plan := (.cut 2 1 2 (.cut 2 1 2 (.tip 20 12) (.tip 21 12)) (.tip 20 11))
private theorem block147_ok : walk ⟨⟨473,58,493⟩,⟨1891,234,1971⟩,⟨945,117,986⟩⟩ block147 = true :=
  by decide +kernel

private def block148 : Plan := (.cut 1 1 1 (.tip 20 11) (.cut 1 2 1 (.tip 21 12) (.tip 20 12)))
private theorem block148_ok : walk ⟨⟨1891,234,1971⟩,⟨945,118,985⟩,⟨945,117,986⟩⟩ block148 = true :=
  by decide +kernel

private def block149 : Plan := .cut 1 2 1 block147 block148
private theorem block149_ok : walk ⟨⟨945,117,986⟩,⟨473,58,493⟩,⟨945,118,985⟩⟩ block149 = true :=
  combine (by decide) block147_ok block148_ok

private def block150 : Plan := .cut 2 1 1 block146 block149
private theorem block150_ok : walk ⟨⟨473,58,493⟩,⟨945,118,985⟩,⟨472,59,493⟩⟩ block150 = true :=
  combine (by decide) block146_ok block149_ok

private def block151 : Plan := (.tip 21 10)
private theorem block151_ok : walk ⟨⟨945,118,985⟩,⟨118,15,123⟩,⟨472,59,493⟩⟩ block151 = true :=
  by decide +kernel

private def block152 : Plan := .cut 2 1 4 block150 block151
private theorem block152_ok : walk ⟨⟨118,15,123⟩,⟨472,59,493⟩,⟨473,58,493⟩⟩ block152 = true :=
  combine (by decide) block150_ok block151_ok

private def block153 : Plan := (.tip 21 10)
private theorem block153_ok : walk ⟨⟨236,29,247⟩,⟨945,116,987⟩,⟨472,59,493⟩⟩ block153 = true :=
  by decide +kernel

private def block154 : Plan := (.cut 1 1 1 (.cut 2 1 2 (.tip 21 11) (.cut 1 2 1 (.cut 2 1 4 (.tip 21 12) (.tip 20 12)) (.tip 21 11))) (.tip 21 10))
private theorem block154_ok : walk ⟨⟨945,116,987⟩,⟨473,58,493⟩,⟨472,59,493⟩⟩ block154 = true :=
  by decide +kernel

private def block155 : Plan := .cut 1 2 1 block153 block154
private theorem block155_ok : walk ⟨⟨472,59,493⟩,⟨236,29,247⟩,⟨473,58,493⟩⟩ block155 = true :=
  combine (by decide) block153_ok block154_ok

private def block156 : Plan := .cut 1 2 1 block152 block155
private theorem block156_ok : walk ⟨⟨473,58,493⟩,⟨118,15,123⟩,⟨236,29,247⟩⟩ block156 = true :=
  combine (by decide) block152_ok block155_ok

private def block157 : Plan := .cut 2 1 2 block145 block156
private theorem block157_ok : walk ⟨⟨118,15,123⟩,⟨236,29,247⟩,⟨237,28,247⟩⟩ block157 = true :=
  combine (by decide) block145_ok block156_ok

private def block158 : Plan := (.tip 21 9)
private theorem block158_ok : walk ⟨⟨59,7,62⟩,⟨473,56,495⟩,⟨236,29,247⟩⟩ block158 = true :=
  by decide +kernel

private def block159 : Plan := (.cut 1 1 1 (.cut 2 1 2 (.tip 21 10) (.cut 1 2 1 (.cut 2 1 4 (.tip 21 11) (.tip 20 11)) (.tip 21 10))) (.tip 21 9))
private theorem block159_ok : walk ⟨⟨473,56,495⟩,⟨237,28,247⟩,⟨236,29,247⟩⟩ block159 = true :=
  by decide +kernel

private def block160 : Plan := .cut 1 4 1 block158 block159
private theorem block160_ok : walk ⟨⟨236,29,247⟩,⟨59,7,62⟩,⟨237,28,247⟩⟩ block160 = true :=
  combine (by decide) block158_ok block159_ok

private def block161 : Plan := .cut 2 1 2 block157 block160
private theorem block161_ok : walk ⟨⟨59,7,62⟩,⟨237,28,247⟩,⟨118,15,123⟩⟩ block161 = true :=
  combine (by decide) block157_ok block160_ok

private def block162 : Plan := (.tip 20 8)
private theorem block162_ok : walk ⟨⟨237,28,247⟩,⟨119,14,123⟩,⟨118,15,123⟩⟩ block162 = true :=
  by decide +kernel

private def block163 : Plan := .cut 1 2 1 block161 block162
private theorem block163_ok : walk ⟨⟨118,15,123⟩,⟨59,7,62⟩,⟨119,14,123⟩⟩ block163 = true :=
  combine (by decide) block161_ok block162_ok

private def block164 : Plan := .cut 1 1 1 block138 block163
private theorem block164_ok : walk ⟨⟨119,14,123⟩,⟨59,8,61⟩,⟨59,7,62⟩⟩ block164 = true :=
  combine (by decide) block138_ok block163_ok

private def block165 : Plan := .cut 1 2 1 block137 block164
private theorem block165_ok : walk ⟨⟨59,7,62⟩,⟨30,3,31⟩,⟨59,8,61⟩⟩ block165 = true :=
  combine (by decide) block137_ok block164_ok

private def block166 : Plan := .cut 1 1 1 block126 block165
private theorem block166_ok : walk ⟨⟨59,8,61⟩,⟨29,4,31⟩,⟨30,3,31⟩⟩ block166 = true :=
  combine (by decide) block126_ok block165_ok

private def block167 : Plan := .cut 1 2 1 block125 block166
private theorem block167_ok : walk ⟨⟨30,3,31⟩,⟨15,2,15⟩,⟨29,4,31⟩⟩ block167 = true :=
  combine (by decide) block125_ok block166_ok

private def block168 : Plan := .cut 2 1 1 block28 block167
private theorem block168_ok : walk ⟨⟨15,2,15⟩,⟨29,4,31⟩,⟨15,1,16⟩⟩ block168 = true :=
  combine (by decide) block28_ok block167_ok

private def block169 : Plan := (.cut 2 1 4 (.tip 8 6) (.cut 1 4 1 (.tip 9 7) (.tip 5 7)))
private theorem block169_ok : walk ⟨⟨7,1,8⟩,⟨29,3,32⟩,⟨29,4,31⟩⟩ block169 = true :=
  by decide +kernel

private def block170 : Plan := (.tip 6 6)
private theorem block170_ok : walk ⟨⟨15,1,16⟩,⟨59,6,63⟩,⟨29,3,32⟩⟩ block170 = true :=
  by decide +kernel

private def block171 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 10 8) (.tip 8 8)) (.tip 10 7))
private theorem block171_ok : walk ⟨⟨59,6,63⟩,⟨117,14,125⟩,⟨58,7,63⟩⟩ block171 = true :=
  by decide +kernel

private def block172 : Plan := (.cut 1 2 1 (.tip 10 7) (.cut 1 2 1 (.tip 8 8) (.tip 10 8)))
private theorem block172_ok : walk ⟨⟨117,14,125⟩,⟨29,4,31⟩,⟨58,7,63⟩⟩ block172 = true :=
  by decide +kernel

private def block173 : Plan := .cut 2 1 2 block171 block172
private theorem block173_ok : walk ⟨⟨29,4,31⟩,⟨58,7,63⟩,⟨59,6,63⟩⟩ block173 = true :=
  combine (by decide) block171_ok block172_ok

private def block174 : Plan := (.tip 8 6)
private theorem block174_ok : walk ⟨⟨58,7,63⟩,⟨29,3,32⟩,⟨59,6,63⟩⟩ block174 = true :=
  by decide +kernel

private def block175 : Plan := .cut 1 1 1 block173 block174
private theorem block175_ok : walk ⟨⟨59,6,63⟩,⟨29,4,31⟩,⟨29,3,32⟩⟩ block175 = true :=
  combine (by decide) block173_ok block174_ok

private def block176 : Plan := .cut 1 2 1 block170 block175
private theorem block176_ok : walk ⟨⟨29,3,32⟩,⟨15,1,16⟩,⟨29,4,31⟩⟩ block176 = true :=
  combine (by decide) block170_ok block175_ok

private def block177 : Plan := .cut 1 2 1 block169 block176
private theorem block177_ok : walk ⟨⟨29,4,31⟩,⟨7,1,8⟩,⟨15,1,16⟩⟩ block177 = true :=
  combine (by decide) block169_ok block176_ok

private def block178 : Plan := .cut 2 1 2 block168 block177
private theorem block178_ok : walk ⟨⟨7,1,8⟩,⟨15,1,16⟩,⟨15,2,15⟩⟩ block178 = true :=
  combine (by decide) block168_ok block177_ok

private def block179 : Plan := (.tip 0 5)
private theorem block179_ok : walk ⟨⟨1,0,1⟩,⟨31,2,31⟩,⟨15,1,16⟩⟩ block179 = true :=
  by decide +kernel

private def block180 : Plan := (.tip 5 6)
private theorem block180_ok : walk ⟨⟨31,2,31⟩,⟨61,6,61⟩,⟨30,3,31⟩⟩ block180 = true :=
  by decide +kernel

private def block181 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 15 9) (.tip 1 9)) (.tip 15 8))
private theorem block181_ok : walk ⟨⟨121,14,121⟩,⟨241,28,243⟩,⟨121,13,122⟩⟩ block181 = true :=
  by decide +kernel

private def block182 : Plan := (.cut 2 1 1 (.tip 16 9) (.cut 1 2 1 (.cut 2 1 2 (.tip 16 10) (.cut 1 4 1 (.tip 15 11) (.tip 16 11))) (.tip 16 10)))
private theorem block182_ok : walk ⟨⟨241,28,243⟩,⟨481,56,487⟩,⟨241,27,244⟩⟩ block182 = true :=
  by decide +kernel

private def block183 : Plan := (.tip 16 9)
private theorem block183_ok : walk ⟨⟨481,56,487⟩,⟨60,7,61⟩,⟨241,27,244⟩⟩ block183 = true :=
  by decide +kernel

private def block184 : Plan := .cut 2 1 4 block182 block183
private theorem block184_ok : walk ⟨⟨60,7,61⟩,⟨241,27,244⟩,⟨241,28,243⟩⟩ block184 = true :=
  combine (by decide) block182_ok block183_ok

private def block185 : Plan := (.tip 1 9)
private theorem block185_ok : walk ⟨⟨121,13,122⟩,⟨483,54,487⟩,⟨241,27,244⟩⟩ block185 = true :=
  by decide +kernel

private def block186 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 15 11) (.tip 16 11)) (.tip 15 10))
private theorem block186_ok : walk ⟨⟨483,54,487⟩,⟨965,110,973⟩,⟨482,55,487⟩⟩ block186 = true :=
  by decide +kernel

private def block187 : Plan := (.cut 1 2 1 (.tip 15 10) (.cut 1 2 1 (.tip 16 11) (.tip 15 11)))
private theorem block187_ok : walk ⟨⟨965,110,973⟩,⟨241,28,243⟩,⟨482,55,487⟩⟩ block187 = true :=
  by decide +kernel

private def block188 : Plan := .cut 2 1 2 block186 block187
private theorem block188_ok : walk ⟨⟨241,28,243⟩,⟨482,55,487⟩,⟨483,54,487⟩⟩ block188 = true :=
  combine (by decide) block186_ok block187_ok

private def block189 : Plan := (.cut 1 2 1 (.tip 16 10) (.cut 1 1 1 (.cut 2 1 2 (.tip 16 11) (.tip 15 11)) (.tip 16 10)))
private theorem block189_ok : walk ⟨⟨482,55,487⟩,⟨241,27,244⟩,⟨483,54,487⟩⟩ block189 = true :=
  by decide +kernel

private def block190 : Plan := .cut 1 1 1 block188 block189
private theorem block190_ok : walk ⟨⟨483,54,487⟩,⟨241,28,243⟩,⟨241,27,244⟩⟩ block190 = true :=
  combine (by decide) block188_ok block189_ok

private def block191 : Plan := .cut 1 2 1 block185 block190
private theorem block191_ok : walk ⟨⟨241,27,244⟩,⟨121,13,122⟩,⟨241,28,243⟩⟩ block191 = true :=
  combine (by decide) block185_ok block190_ok

private def block192 : Plan := .cut 1 2 1 block184 block191
private theorem block192_ok : walk ⟨⟨241,28,243⟩,⟨60,7,61⟩,⟨121,13,122⟩⟩ block192 = true :=
  combine (by decide) block184_ok block191_ok

private def block193 : Plan := .cut 2 1 2 block181 block192
private theorem block193_ok : walk ⟨⟨60,7,61⟩,⟨121,13,122⟩,⟨121,14,121⟩⟩ block193 = true :=
  combine (by decide) block181_ok block192_ok

private def block194 : Plan := (.cut 1 2 1 (.tip 3 8) (.cut 1 1 1 (.cut 2 1 2 (.tip 1 9) (.tip 15 9)) (.tip 1 8)))
private theorem block194_ok : walk ⟨⟨121,13,122⟩,⟨61,6,61⟩,⟨121,14,121⟩⟩ block194 = true :=
  by decide +kernel

private def block195 : Plan := .cut 2 1 1 block193 block194
private theorem block195_ok : walk ⟨⟨61,6,61⟩,⟨121,14,121⟩,⟨60,7,61⟩⟩ block195 = true :=
  combine (by decide) block193_ok block194_ok

private def block196 : Plan := (.tip 15 7)
private theorem block196_ok : walk ⟨⟨15,2,15⟩,⟨120,15,121⟩,⟨121,14,121⟩⟩ block196 = true :=
  by decide +kernel

private def block197 : Plan := (.cut 2 1 2 (.cut 2 1 1 (.tip 16 10) (.cut 1 2 1 (.tip 15 11) (.tip 16 11))) (.tip 16 10))
private theorem block197_ok : walk ⟨⟨240,29,243⟩,⟨481,57,486⟩,⟨481,58,485⟩⟩ block197 = true :=
  by decide +kernel

private def block198 : Plan := (.cut 2 1 2 (.cut 2 1 2 (.tip 15 11) (.tip 16 11)) (.tip 15 10))
private theorem block198_ok : walk ⟨⟨241,28,243⟩,⟨963,114,971⟩,⟨481,57,486⟩⟩ block198 = true :=
  by decide +kernel

private def block199 : Plan := (.cut 1 1 1 (.tip 15 10) (.cut 1 2 1 (.tip 16 11) (.tip 15 11)))
private theorem block199_ok : walk ⟨⟨963,114,971⟩,⟨481,58,485⟩,⟨481,57,486⟩⟩ block199 = true :=
  by decide +kernel

private def block200 : Plan := .cut 1 2 1 block198 block199
private theorem block200_ok : walk ⟨⟨481,57,486⟩,⟨241,28,243⟩,⟨481,58,485⟩⟩ block200 = true :=
  combine (by decide) block198_ok block199_ok

private def block201 : Plan := .cut 2 1 1 block197 block200
private theorem block201_ok : walk ⟨⟨241,28,243⟩,⟨481,58,485⟩,⟨240,29,243⟩⟩ block201 = true :=
  combine (by decide) block197_ok block200_ok

private def block202 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 15 11) (.tip 16 11)) (.tip 15 10))
private theorem block202_ok : walk ⟨⟨481,58,485⟩,⟨961,118,969⟩,⟨480,59,485⟩⟩ block202 = true :=
  by decide +kernel

private def block203 : Plan := (.cut 1 4 1 (.tip 15 10) (.cut 1 2 1 (.tip 16 11) (.tip 15 11)))
private theorem block203_ok : walk ⟨⟨961,118,969⟩,⟨120,15,121⟩,⟨480,59,485⟩⟩ block203 = true :=
  by decide +kernel

private def block204 : Plan := .cut 2 1 4 block202 block203
private theorem block204_ok : walk ⟨⟨120,15,121⟩,⟨480,59,485⟩,⟨481,58,485⟩⟩ block204 = true :=
  combine (by decide) block202_ok block203_ok

private def block205 : Plan := (.cut 1 2 1 (.tip 16 10) (.cut 1 1 1 (.cut 2 1 2 (.tip 16 11) (.tip 15 11)) (.tip 16 10)))
private theorem block205_ok : walk ⟨⟨480,59,485⟩,⟨240,29,243⟩,⟨481,58,485⟩⟩ block205 = true :=
  by decide +kernel

private def block206 : Plan := .cut 1 2 1 block204 block205
private theorem block206_ok : walk ⟨⟨481,58,485⟩,⟨120,15,121⟩,⟨240,29,243⟩⟩ block206 = true :=
  combine (by decide) block204_ok block205_ok

private def block207 : Plan := .cut 2 1 2 block201 block206
private theorem block207_ok : walk ⟨⟨120,15,121⟩,⟨240,29,243⟩,⟨241,28,243⟩⟩ block207 = true :=
  combine (by decide) block201_ok block206_ok

private def block208 : Plan := (.tip 16 9)
private theorem block208_ok : walk ⟨⟨60,7,61⟩,⟨481,56,487⟩,⟨240,29,243⟩⟩ block208 = true :=
  by decide +kernel

private def block209 : Plan := (.cut 1 1 1 (.cut 2 1 2 (.tip 16 10) (.cut 1 2 1 (.cut 2 1 4 (.tip 16 11) (.tip 15 11)) (.tip 16 10))) (.tip 16 9))
private theorem block209_ok : walk ⟨⟨481,56,487⟩,⟨241,28,243⟩,⟨240,29,243⟩⟩ block209 = true :=
  by decide +kernel

private def block210 : Plan := .cut 1 4 1 block208 block209
private theorem block210_ok : walk ⟨⟨240,29,243⟩,⟨60,7,61⟩,⟨241,28,243⟩⟩ block210 = true :=
  combine (by decide) block208_ok block209_ok

private def block211 : Plan := .cut 2 1 2 block207 block210
private theorem block211_ok : walk ⟨⟨60,7,61⟩,⟨241,28,243⟩,⟨120,15,121⟩⟩ block211 = true :=
  combine (by decide) block207_ok block210_ok

private def block212 : Plan := (.tip 15 8)
private theorem block212_ok : walk ⟨⟨241,28,243⟩,⟨121,14,121⟩,⟨120,15,121⟩⟩ block212 = true :=
  by decide +kernel

private def block213 : Plan := .cut 1 2 1 block211 block212
private theorem block213_ok : walk ⟨⟨120,15,121⟩,⟨60,7,61⟩,⟨121,14,121⟩⟩ block213 = true :=
  combine (by decide) block211_ok block212_ok

private def block214 : Plan := .cut 1 4 1 block196 block213
private theorem block214_ok : walk ⟨⟨121,14,121⟩,⟨15,2,15⟩,⟨60,7,61⟩⟩ block214 = true :=
  combine (by decide) block196_ok block213_ok

private def block215 : Plan := .cut 2 1 4 block195 block214
private theorem block215_ok : walk ⟨⟨15,2,15⟩,⟨60,7,61⟩,⟨61,6,61⟩⟩ block215 = true :=
  combine (by decide) block195_ok block214_ok

private def block216 : Plan := (.tip 3 8)
private theorem block216_ok : walk ⟨⟨121,12,123⟩,⟨241,26,245⟩,⟨120,13,123⟩⟩ block216 = true :=
  by decide +kernel

private def block217 : Plan := (.cut 1 2 1 (.cut 2 1 4 (.tip 1 9) (.tip 17 9)) (.cut 1 2 1 (.cut 2 1 2 (.tip 1 9) (.tip 2 9)) (.tip 1 9)))
private theorem block217_ok : walk ⟨⟨241,26,245⟩,⟨60,7,61⟩,⟨120,13,123⟩⟩ block217 = true :=
  by decide +kernel

private def block218 : Plan := .cut 2 1 2 block216 block217
private theorem block218_ok : walk ⟨⟨60,7,61⟩,⟨120,13,123⟩,⟨121,12,123⟩⟩ block218 = true :=
  combine (by decide) block216_ok block217_ok

private def block219 : Plan := (.tip 4 7)
private theorem block219_ok : walk ⟨⟨120,13,123⟩,⟨30,3,31⟩,⟨121,12,123⟩⟩ block219 = true :=
  by decide +kernel

private def block220 : Plan := .cut 2 1 2 block218 block219
private theorem block220_ok : walk ⟨⟨30,3,31⟩,⟨121,12,123⟩,⟨60,7,61⟩⟩ block220 = true :=
  combine (by decide) block218_ok block219_ok

private def block221 : Plan := (.cut 1 1 1 (.tip 3 7) (.cut 1 2 1 (.cut 2 1 2 (.tip 1 8) (.cut 1 4 1 (.tip 16 9) (.tip 1 9))) (.tip 3 8)))
private theorem block221_ok : walk ⟨⟨121,12,123⟩,⟨61,6,61⟩,⟨60,7,61⟩⟩ block221 = true :=
  by decide +kernel

private def block222 : Plan := .cut 1 2 1 block220 block221
private theorem block222_ok : walk ⟨⟨60,7,61⟩,⟨30,3,31⟩,⟨61,6,61⟩⟩ block222 = true :=
  combine (by decide) block220_ok block221_ok

private def block223 : Plan := .cut 1 2 1 block215 block222
private theorem block223_ok : walk ⟨⟨61,6,61⟩,⟨15,2,15⟩,⟨30,3,31⟩⟩ block223 = true :=
  combine (by decide) block215_ok block222_ok

private def block224 : Plan := .cut 2 1 2 block180 block223
private theorem block224_ok : walk ⟨⟨15,2,15⟩,⟨30,3,31⟩,⟨31,2,31⟩⟩ block224 = true :=
  combine (by decide) block180_ok block223_ok

private def block225 : Plan := (.tip 5 5)
private theorem block225_ok : walk ⟨⟨30,3,31⟩,⟨15,1,16⟩,⟨31,2,31⟩⟩ block225 = true :=
  by decide +kernel

private def block226 : Plan := .cut 1 1 1 block224 block225
private theorem block226_ok : walk ⟨⟨31,2,31⟩,⟨15,2,15⟩,⟨15,1,16⟩⟩ block226 = true :=
  combine (by decide) block224_ok block225_ok

private def block227 : Plan := .cut 1 16 1 block179 block226
private theorem block227_ok : walk ⟨⟨15,1,16⟩,⟨1,0,1⟩,⟨15,2,15⟩⟩ block227 = true :=
  combine (by decide) block179_ok block226_ok

private def block228 : Plan := .cut 2 1 8 block178 block227
private theorem block228_ok : walk ⟨⟨1,0,1⟩,⟨15,2,15⟩,⟨7,1,8⟩⟩ block228 = true :=
  combine (by decide) block178_ok block227_ok

private def block229 : Plan := (.cut 2 1 2 (.cut 2 1 1 (.tip 7 7) (.cut 1 2 1 (.tip 0 8) (.tip 7 8))) (.tip 7 7))
private theorem block229_ok : walk ⟨⟨29,5,30⟩,⟨58,11,59⟩,⟨57,12,59⟩⟩ block229 = true :=
  by decide +kernel

private def block230 : Plan := (.cut 2 1 2 (.cut 2 1 2 (.tip 0 8) (.tip 7 8)) (.tip 0 7))
private theorem block230_ok : walk ⟨⟨29,6,29⟩,⟨115,24,117⟩,⟨58,11,59⟩⟩ block230 = true :=
  by decide +kernel

private def block231 : Plan := (.cut 1 1 1 (.tip 0 7) (.cut 1 2 1 (.tip 7 8) (.tip 0 8)))
private theorem block231_ok : walk ⟨⟨115,24,117⟩,⟨57,12,59⟩,⟨58,11,59⟩⟩ block231 = true :=
  by decide +kernel

private def block232 : Plan := .cut 1 2 1 block230 block231
private theorem block232_ok : walk ⟨⟨58,11,59⟩,⟨29,6,29⟩,⟨57,12,59⟩⟩ block232 = true :=
  combine (by decide) block230_ok block231_ok

private def block233 : Plan := .cut 2 1 1 block229 block232
private theorem block233_ok : walk ⟨⟨29,6,29⟩,⟨57,12,59⟩,⟨29,5,30⟩⟩ block233 = true :=
  combine (by decide) block229_ok block232_ok

private def block234 : Plan := (.cut 1 2 1 (.tip 0 6) (.cut 1 2 1 (.tip 7 7) (.cut 1 1 1 (.cut 2 1 2 (.tip 7 8) (.tip 0 8)) (.tip 7 7))))
private theorem block234_ok : walk ⟨⟨57,12,59⟩,⟨14,3,15⟩,⟨29,5,30⟩⟩ block234 = true :=
  by decide +kernel

private def block235 : Plan := .cut 2 1 2 block233 block234
private theorem block235_ok : walk ⟨⟨14,3,15⟩,⟨29,5,30⟩,⟨29,6,29⟩⟩ block235 = true :=
  combine (by decide) block233_ok block234_ok

private def block236 : Plan := (.cut 2 1 2 (.tip 6 6) (.cut 1 4 1 (.tip 1 7) (.tip 6 7)))
private theorem block236_ok : walk ⟨⟨15,2,15⟩,⟨59,10,59⟩,⟨29,5,30⟩⟩ block236 = true :=
  by decide +kernel

private def block237 : Plan := (.cut 1 1 1 (.cut 2 1 2 (.tip 7 7) (.cut 1 2 1 (.cut 2 1 4 (.tip 7 8) (.tip 0 8)) (.tip 7 7))) (.tip 7 6))
private theorem block237_ok : walk ⟨⟨59,10,59⟩,⟨29,6,29⟩,⟨29,5,30⟩⟩ block237 = true :=
  by decide +kernel

private def block238 : Plan := .cut 1 2 1 block236 block237
private theorem block238_ok : walk ⟨⟨29,5,30⟩,⟨15,2,15⟩,⟨29,6,29⟩⟩ block238 = true :=
  combine (by decide) block236_ok block237_ok

private def block239 : Plan := .cut 2 1 1 block235 block238
private theorem block239_ok : walk ⟨⟨15,2,15⟩,⟨29,6,29⟩,⟨14,3,15⟩⟩ block239 = true :=
  combine (by decide) block235_ok block238_ok

private def block240 : Plan := (.tip 0 5)
private theorem block240_ok : walk ⟨⟨29,6,29⟩,⟨7,2,7⟩,⟨14,3,15⟩⟩ block240 = true :=
  by decide +kernel

private def block241 : Plan := .cut 2 1 2 block239 block240
private theorem block241_ok : walk ⟨⟨7,2,7⟩,⟨14,3,15⟩,⟨15,2,15⟩⟩ block241 = true :=
  combine (by decide) block239_ok block240_ok

private def block242 : Plan := (.cut 2 1 2 (.tip 8 6) (.cut 1 2 1 (.cut 2 1 4 (.tip 7 7) (.tip 0 7)) (.tip 7 6)))
private theorem block242_ok : walk ⟨⟨14,3,15⟩,⟨28,5,31⟩,⟨29,4,31⟩⟩ block242 = true :=
  by decide +kernel

private def block243 : Plan := (.cut 1 4 1 (.tip 9 6) (.tip 8 6))
private theorem block243_ok : walk ⟨⟨28,5,31⟩,⟨7,1,8⟩,⟨29,4,31⟩⟩ block243 = true :=
  by decide +kernel

private def block244 : Plan := .cut 2 1 2 block242 block243
private theorem block244_ok : walk ⟨⟨7,1,8⟩,⟨29,4,31⟩,⟨14,3,15⟩⟩ block244 = true :=
  combine (by decide) block242_ok block243_ok

private def block245 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 11 7) (.tip 6 7)) (.tip 11 6))
private theorem block245_ok : walk ⟨⟨29,4,31⟩,⟨59,8,61⟩,⟨29,5,30⟩⟩ block245 = true :=
  by decide +kernel

private def block246 : Plan := (.cut 2 1 4 (.cut 2 1 1 (.tip 1 7) (.cut 1 2 1 (.tip 2 8) (.tip 1 8))) (.tip 1 7))
private theorem block246_ok : walk ⟨⟨15,2,15⟩,⟨59,9,60⟩,⟨59,8,61⟩⟩ block246 = true :=
  by decide +kernel

private def block247 : Plan := (.cut 1 2 1 (.tip 6 7) (.tip 11 7))
private theorem block247_ok : walk ⟨⟨59,9,60⟩,⟨29,5,30⟩,⟨59,8,61⟩⟩ block247 = true :=
  by decide +kernel

private def block248 : Plan := .cut 1 2 1 block246 block247
private theorem block248_ok : walk ⟨⟨59,8,61⟩,⟨15,2,15⟩,⟨29,5,30⟩⟩ block248 = true :=
  combine (by decide) block246_ok block247_ok

private def block249 : Plan := .cut 2 1 2 block245 block248
private theorem block249_ok : walk ⟨⟨15,2,15⟩,⟨29,5,30⟩,⟨29,4,31⟩⟩ block249 = true :=
  combine (by decide) block245_ok block248_ok

private def block250 : Plan := (.cut 1 2 1 (.cut 2 1 2 (.tip 7 6) (.cut 1 4 1 (.tip 0 7) (.tip 7 7))) (.tip 8 6))
private theorem block250_ok : walk ⟨⟨29,5,30⟩,⟨14,3,15⟩,⟨29,4,31⟩⟩ block250 = true :=
  by decide +kernel

private def block251 : Plan := .cut 1 1 1 block249 block250
private theorem block251_ok : walk ⟨⟨29,4,31⟩,⟨15,2,15⟩,⟨14,3,15⟩⟩ block251 = true :=
  combine (by decide) block249_ok block250_ok

private def block252 : Plan := .cut 1 2 1 block244 block251
private theorem block252_ok : walk ⟨⟨14,3,15⟩,⟨7,1,8⟩,⟨15,2,15⟩⟩ block252 = true :=
  combine (by decide) block244_ok block251_ok

private def block253 : Plan := .cut 1 1 1 block241 block252
private theorem block253_ok : walk ⟨⟨15,2,15⟩,⟨7,2,7⟩,⟨7,1,8⟩⟩ block253 = true :=
  combine (by decide) block241_ok block252_ok

private def block254 : Plan := .cut 1 8 1 block228 block253
private theorem block254_ok : walk ⟨⟨7,1,8⟩,⟨1,0,1⟩,⟨7,2,7⟩⟩ block254 = true :=
  combine (by decide) block228_ok block253_ok

private def block255 : Plan := .cut 2 1 4 block21 block254
private theorem block255_ok : walk ⟨⟨1,0,1⟩,⟨7,2,7⟩,⟨3,1,4⟩⟩ block255 = true :=
  combine (by decide) block21_ok block254_ok

private def block256 : Plan := (.tip 0 3)
private theorem block256_ok : walk ⟨⟨7,2,7⟩,⟨3,2,3⟩,⟨3,1,4⟩⟩ block256 = true :=
  by decide +kernel

private def block257 : Plan := .cut 1 4 1 block255 block256
private theorem block257_ok : walk ⟨⟨3,1,4⟩,⟨1,0,1⟩,⟨3,2,3⟩⟩ block257 = true :=
  combine (by decide) block255_ok block256_ok

private def block258 : Plan := .cut 2 1 2 block2 block257
private theorem block258_ok : walk ⟨⟨1,0,1⟩,⟨3,2,3⟩,⟨1,1,2⟩⟩ block258 = true :=
  combine (by decide) block2_ok block257_ok

private def block259 : Plan := (.tip 0 2)
private theorem block259_ok : walk ⟨⟨3,2,3⟩,⟨1,2,1⟩,⟨1,1,2⟩⟩ block259 = true :=
  by decide +kernel

private def block260 : Plan := .cut 1 2 1 block258 block259
private theorem block260_ok : walk ⟨⟨1,1,2⟩,⟨1,0,1⟩,⟨1,2,1⟩⟩ block260 = true :=
  combine (by decide) block258_ok block259_ok

private def block261 : Plan := .cut 2 1 1 block1 block260
private theorem block261_ok : walk ⟨⟨1,0,1⟩,⟨1,2,1⟩,⟨0,1,1⟩⟩ block261 = true :=
  combine (by decide) block1_ok block260_ok

private def block262 : Plan := (.tip 0 2)
private theorem block262_ok : walk ⟨⟨1,2,1⟩,⟨0,1,0⟩,⟨0,1,1⟩⟩ block262 = true :=
  by decide +kernel

private def block263 : Plan := .cut 2 1 2 block261 block262
private theorem block263_ok : walk ⟨⟨0,1,0⟩,⟨0,1,1⟩,⟨1,0,1⟩⟩ block263 = true :=
  combine (by decide) block261_ok block262_ok

private def block264 : Plan := (.tip 0 2)
private theorem block264_ok : walk ⟨⟨0,0,1⟩,⟨1,0,3⟩,⟨0,1,1⟩⟩ block264 = true :=
  by decide +kernel

private def block265 : Plan := (.tip 0 3)
private theorem block265_ok : walk ⟨⟨1,0,3⟩,⟨3,0,5⟩,⟨1,1,2⟩⟩ block265 = true :=
  by decide +kernel

private def block266 : Plan := (.cut 2 1 2 (.cut 2 1 1 (.tip 0 6) (.cut 1 2 1 (.tip 7 7) (.tip 0 7))) (.tip 0 6))
private theorem block266_ok : walk ⟨⟨6,1,9⟩,⟨13,1,18⟩,⟨13,2,17⟩⟩ block266 = true :=
  by decide +kernel

private def block267 : Plan := (.tip 0 6)
private theorem block267_ok : walk ⟨⟨7,0,9⟩,⟨27,2,35⟩,⟨13,1,18⟩⟩ block267 = true :=
  by decide +kernel

private def block268 : Plan := (.cut 1 1 1 (.cut 2 1 2 (.cut 2 1 1 (.tip 7 7) (.cut 1 2 1 (.tip 0 8) (.tip 7 8))) (.tip 7 7)) (.tip 0 6))
private theorem block268_ok : walk ⟨⟨27,2,35⟩,⟨13,2,17⟩,⟨13,1,18⟩⟩ block268 = true :=
  by decide +kernel

private def block269 : Plan := .cut 1 2 1 block267 block268
private theorem block269_ok : walk ⟨⟨13,1,18⟩,⟨7,0,9⟩,⟨13,2,17⟩⟩ block269 = true :=
  combine (by decide) block267_ok block268_ok

private def block270 : Plan := .cut 2 1 1 block266 block269
private theorem block270_ok : walk ⟨⟨7,0,9⟩,⟨13,2,17⟩,⟨6,1,9⟩⟩ block270 = true :=
  combine (by decide) block266_ok block269_ok

private def block271 : Plan := (.cut 2 1 4 (.cut 2 1 1 (.tip 0 6) (.cut 1 2 1 (.tip 7 7) (.tip 0 7))) (.tip 0 6))
private theorem block271_ok : walk ⟨⟨3,1,4⟩,⟨12,3,17⟩,⟨13,2,17⟩⟩ block271 = true :=
  by decide +kernel

private def block272 : Plan := (.cut 1 2 1 (.tip 0 6) (.cut 1 1 1 (.cut 2 1 2 (.tip 0 7) (.tip 7 7)) (.tip 0 6)))
private theorem block272_ok : walk ⟨⟨12,3,17⟩,⟨6,1,9⟩,⟨13,2,17⟩⟩ block272 = true :=
  by decide +kernel

private def block273 : Plan := .cut 1 2 1 block271 block272
private theorem block273_ok : walk ⟨⟨13,2,17⟩,⟨3,1,4⟩,⟨6,1,9⟩⟩ block273 = true :=
  combine (by decide) block271_ok block272_ok

private def block274 : Plan := .cut 2 1 2 block270 block273
private theorem block274_ok : walk ⟨⟨3,1,4⟩,⟨6,1,9⟩,⟨7,0,9⟩⟩ block274 = true :=
  combine (by decide) block270_ok block273_ok

private def block275 : Plan := (.tip 0 4)
private theorem block275_ok : walk ⟨⟨6,1,9⟩,⟨3,0,5⟩,⟨7,0,9⟩⟩ block275 = true :=
  by decide +kernel

private def block276 : Plan := .cut 2 1 1 block274 block275
private theorem block276_ok : walk ⟨⟨3,0,5⟩,⟨7,0,9⟩,⟨3,1,4⟩⟩ block276 = true :=
  combine (by decide) block274_ok block275_ok

private def block277 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 0 6) (.cut 1 2 1 (.tip 6 6) (.tip 7 6))) (.tip 0 5))
private theorem block277_ok : walk ⟨⟨7,0,9⟩,⟨15,0,17⟩,⟨7,1,8⟩⟩ block277 = true :=
  by decide +kernel

private def block278 : Plan := (.cut 1 8 1 (.tip 0 5) (.cut 1 2 1 (.tip 9 6) (.tip 0 6)))
private theorem block278_ok : walk ⟨⟨15,0,17⟩,⟨1,0,1⟩,⟨7,1,8⟩⟩ block278 = true :=
  by decide +kernel

private def block279 : Plan := .cut 2 1 8 block277 block278
private theorem block279_ok : walk ⟨⟨1,0,1⟩,⟨7,1,8⟩,⟨7,0,9⟩⟩ block279 = true :=
  combine (by decide) block277_ok block278_ok

private def block280 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 7 7) (.tip 0 7)) (.tip 7 6))
private theorem block280_ok : walk ⟨⟨13,2,17⟩,⟨27,4,33⟩,⟨13,3,16⟩⟩ block280 = true :=
  by decide +kernel

private def block281 : Plan := (.cut 1 2 1 (.cut 2 1 4 (.tip 7 7) (.tip 6 7)) (.cut 1 2 1 (.cut 2 1 2 (.tip 7 7) (.tip 0 7)) (.tip 7 7)))
private theorem block281_ok : walk ⟨⟨27,4,33⟩,⟨7,1,8⟩,⟨13,3,16⟩⟩ block281 = true :=
  by decide +kernel

private def block282 : Plan := .cut 2 1 2 block280 block281
private theorem block282_ok : walk ⟨⟨7,1,8⟩,⟨13,3,16⟩,⟨13,2,17⟩⟩ block282 = true :=
  combine (by decide) block280_ok block281_ok

private def block283 : Plan := (.cut 1 4 1 (.tip 0 6) (.cut 1 1 1 (.cut 2 1 2 (.tip 0 7) (.tip 7 7)) (.tip 0 6)))
private theorem block283_ok : walk ⟨⟨13,3,16⟩,⟨3,1,4⟩,⟨13,2,17⟩⟩ block283 = true :=
  by decide +kernel

private def block284 : Plan := .cut 2 1 2 block282 block283
private theorem block284_ok : walk ⟨⟨3,1,4⟩,⟨13,2,17⟩,⟨7,1,8⟩⟩ block284 = true :=
  combine (by decide) block282_ok block283_ok

private def block285 : Plan := (.cut 2 1 2 (.cut 2 1 1 (.tip 7 7) (.tip 0 7)) (.tip 7 7))
private theorem block285_ok : walk ⟨⟨14,1,17⟩,⟨27,3,34⟩,⟨27,2,35⟩⟩ block285 = true :=
  by decide +kernel

private def block286 : Plan := (.cut 1 2 1 (.tip 7 7) (.cut 1 1 1 (.cut 2 1 2 (.tip 7 8) (.tip 0 8)) (.tip 7 7)))
private theorem block286_ok : walk ⟨⟨27,3,34⟩,⟨13,2,17⟩,⟨27,2,35⟩⟩ block286 = true :=
  by decide +kernel

private def block287 : Plan := .cut 2 1 1 block285 block286
private theorem block287_ok : walk ⟨⟨13,2,17⟩,⟨27,2,35⟩,⟨14,1,17⟩⟩ block287 = true :=
  combine (by decide) block285_ok block286_ok

private def block288 : Plan := (.tip 0 6)
private theorem block288_ok : walk ⟨⟨27,2,35⟩,⟨7,0,9⟩,⟨14,1,17⟩⟩ block288 = true :=
  by decide +kernel

private def block289 : Plan := .cut 2 1 2 block287 block288
private theorem block289_ok : walk ⟨⟨7,0,9⟩,⟨14,1,17⟩,⟨13,2,17⟩⟩ block289 = true :=
  combine (by decide) block287_ok block288_ok

private def block290 : Plan := (.cut 1 2 1 (.cut 2 1 2 (.tip 7 6) (.cut 1 4 1 (.tip 6 7) (.cut 1 1 1 (.tip 7 7) (.tip 6 7)))) (.tip 7 6))
private theorem block290_ok : walk ⟨⟨14,1,17⟩,⟨7,1,8⟩,⟨13,2,17⟩⟩ block290 = true :=
  by decide +kernel

private def block291 : Plan := .cut 1 1 1 block289 block290
private theorem block291_ok : walk ⟨⟨13,2,17⟩,⟨7,0,9⟩,⟨7,1,8⟩⟩ block291 = true :=
  combine (by decide) block289_ok block290_ok

private def block292 : Plan := .cut 1 2 1 block284 block291
private theorem block292_ok : walk ⟨⟨7,1,8⟩,⟨3,1,4⟩,⟨7,0,9⟩⟩ block292 = true :=
  combine (by decide) block284_ok block291_ok

private def block293 : Plan := .cut 1 4 1 block279 block292
private theorem block293_ok : walk ⟨⟨7,0,9⟩,⟨1,0,1⟩,⟨3,1,4⟩⟩ block293 = true :=
  combine (by decide) block279_ok block292_ok

private def block294 : Plan := .cut 2 1 4 block276 block293
private theorem block294_ok : walk ⟨⟨1,0,1⟩,⟨3,1,4⟩,⟨3,0,5⟩⟩ block294 = true :=
  combine (by decide) block276_ok block293_ok

private def block295 : Plan := (.tip 0 3)
private theorem block295_ok : walk ⟨⟨3,1,4⟩,⟨1,1,2⟩,⟨3,0,5⟩⟩ block295 = true :=
  by decide +kernel

private def block296 : Plan := .cut 1 2 1 block294 block295
private theorem block296_ok : walk ⟨⟨3,0,5⟩,⟨1,0,1⟩,⟨1,1,2⟩⟩ block296 = true :=
  combine (by decide) block294_ok block295_ok

private def block297 : Plan := .cut 2 1 2 block265 block296
private theorem block297_ok : walk ⟨⟨1,0,1⟩,⟨1,1,2⟩,⟨1,0,3⟩⟩ block297 = true :=
  combine (by decide) block265_ok block296_ok

private def block298 : Plan := (.tip 0 2)
private theorem block298_ok : walk ⟨⟨1,1,2⟩,⟨0,1,1⟩,⟨1,0,3⟩⟩ block298 = true :=
  by decide +kernel

private def block299 : Plan := .cut 1 1 1 block297 block298
private theorem block299_ok : walk ⟨⟨1,0,3⟩,⟨1,0,1⟩,⟨0,1,1⟩⟩ block299 = true :=
  combine (by decide) block297_ok block298_ok

private def block300 : Plan := .cut 1 2 1 block264 block299
private theorem block300_ok : walk ⟨⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,1⟩⟩ block300 = true :=
  combine (by decide) block264_ok block299_ok

private def block301 : Plan := .cut 2 1 1 block263 block300
private theorem block301_ok : walk ⟨⟨0,0,1⟩,⟨1,0,1⟩,⟨0,1,0⟩⟩ block301 = true :=
  combine (by decide) block263_ok block300_ok

private def block302 : Plan := (.tip 0 2)
private theorem block302_ok : walk ⟨⟨1,1,0⟩,⟨2,1,1⟩,⟨3,0,1⟩⟩ block302 = true :=
  by decide +kernel

private def block303 : Plan := (.tip 0 3)
private theorem block303_ok : walk ⟨⟨2,1,1⟩,⟨4,1,3⟩,⟨5,0,3⟩⟩ block303 = true :=
  by decide +kernel

private def block304 : Plan := (.tip 7 6)
private theorem block304_ok : walk ⟨⟨17,2,13⟩,⟨33,4,27⟩,⟨17,1,14⟩⟩ block304 = true :=
  by decide +kernel

private def block305 : Plan := (.cut 1 2 1 (.cut 2 1 4 (.cut 2 1 1 (.tip 6 7) (.cut 1 2 1 (.tip 7 8) (.tip 6 8))) (.tip 6 7)) (.tip 7 6))
private theorem block305_ok : walk ⟨⟨33,4,27⟩,⟨8,1,7⟩,⟨17,1,14⟩⟩ block305 = true :=
  by decide +kernel

private def block306 : Plan := .cut 2 1 2 block304 block305
private theorem block306_ok : walk ⟨⟨8,1,7⟩,⟨17,1,14⟩,⟨17,2,13⟩⟩ block306 = true :=
  combine (by decide) block304_ok block305_ok

private def block307 : Plan := (.tip 0 6)
private theorem block307_ok : walk ⟨⟨9,0,7⟩,⟨35,2,27⟩,⟨17,1,14⟩⟩ block307 = true :=
  by decide +kernel

private def block308 : Plan := (.cut 2 1 2 (.cut 2 1 1 (.tip 7 7) (.cut 1 2 1 (.tip 0 8) (.tip 7 8))) (.tip 7 7))
private theorem block308_ok : walk ⟨⟨17,2,13⟩,⟨34,3,27⟩,⟨35,2,27⟩⟩ block308 = true :=
  by decide +kernel

private def block309 : Plan := (.cut 1 2 1 (.tip 7 7) (.cut 1 1 1 (.tip 0 7) (.tip 7 7)))
private theorem block309_ok : walk ⟨⟨34,3,27⟩,⟨17,1,14⟩,⟨35,2,27⟩⟩ block309 = true :=
  by decide +kernel

private def block310 : Plan := .cut 1 1 1 block308 block309
private theorem block310_ok : walk ⟨⟨35,2,27⟩,⟨17,2,13⟩,⟨17,1,14⟩⟩ block310 = true :=
  combine (by decide) block308_ok block309_ok

private def block311 : Plan := .cut 1 2 1 block307 block310
private theorem block311_ok : walk ⟨⟨17,1,14⟩,⟨9,0,7⟩,⟨17,2,13⟩⟩ block311 = true :=
  combine (by decide) block307_ok block310_ok

private def block312 : Plan := .cut 2 1 1 block306 block311
private theorem block312_ok : walk ⟨⟨9,0,7⟩,⟨17,2,13⟩,⟨8,1,7⟩⟩ block312 = true :=
  combine (by decide) block306_ok block311_ok

private def block313 : Plan := (.cut 2 1 4 (.cut 2 1 1 (.tip 0 6) (.cut 1 2 1 (.tip 7 7) (.tip 0 7))) (.tip 0 6))
private theorem block313_ok : walk ⟨⟨4,1,3⟩,⟨16,3,13⟩,⟨17,2,13⟩⟩ block313 = true :=
  by decide +kernel

private def block314 : Plan := (.cut 2 1 2 (.cut 2 1 2 (.tip 7 7) (.cut 1 2 1 (.tip 0 7) (.tip 7 7))) (.cut 1 4 1 (.tip 6 7) (.tip 7 7)))
private theorem block314_ok : walk ⟨⟨8,1,7⟩,⟨33,4,27⟩,⟨16,3,13⟩⟩ block314 = true :=
  by decide +kernel

private def block315 : Plan := (.cut 1 1 1 (.tip 7 6) (.cut 1 2 1 (.tip 0 7) (.tip 7 7)))
private theorem block315_ok : walk ⟨⟨33,4,27⟩,⟨17,2,13⟩,⟨16,3,13⟩⟩ block315 = true :=
  by decide +kernel

private def block316 : Plan := .cut 1 2 1 block314 block315
private theorem block316_ok : walk ⟨⟨16,3,13⟩,⟨8,1,7⟩,⟨17,2,13⟩⟩ block316 = true :=
  combine (by decide) block314_ok block315_ok

private def block317 : Plan := .cut 1 2 1 block313 block316
private theorem block317_ok : walk ⟨⟨17,2,13⟩,⟨4,1,3⟩,⟨8,1,7⟩⟩ block317 = true :=
  combine (by decide) block313_ok block316_ok

private def block318 : Plan := .cut 2 1 2 block312 block317
private theorem block318_ok : walk ⟨⟨4,1,3⟩,⟨8,1,7⟩,⟨9,0,7⟩⟩ block318 = true :=
  combine (by decide) block312_ok block317_ok

private def block319 : Plan := (.cut 2 1 8 (.cut 2 1 2 (.tip 0 6) (.tip 5 6)) (.tip 0 5))
private theorem block319_ok : walk ⟨⟨1,0,1⟩,⟨17,0,15⟩,⟨8,1,7⟩⟩ block319 = true :=
  by decide +kernel

private def block320 : Plan := (.cut 1 1 1 (.tip 0 5) (.cut 1 2 1 (.cut 2 1 2 (.tip 7 6) (.cut 1 4 1 (.tip 6 7) (.tip 6 7))) (.tip 0 6)))
private theorem block320_ok : walk ⟨⟨17,0,15⟩,⟨9,0,7⟩,⟨8,1,7⟩⟩ block320 = true :=
  by decide +kernel

private def block321 : Plan := .cut 1 8 1 block319 block320
private theorem block321_ok : walk ⟨⟨8,1,7⟩,⟨1,0,1⟩,⟨9,0,7⟩⟩ block321 = true :=
  combine (by decide) block319_ok block320_ok

private def block322 : Plan := .cut 2 1 4 block318 block321
private theorem block322_ok : walk ⟨⟨1,0,1⟩,⟨9,0,7⟩,⟨4,1,3⟩⟩ block322 = true :=
  combine (by decide) block318_ok block321_ok

private def block323 : Plan := (.tip 0 4)
private theorem block323_ok : walk ⟨⟨5,0,3⟩,⟨9,1,6⟩,⟨9,0,7⟩⟩ block323 = true :=
  by decide +kernel

private def block324 : Plan := (.cut 2 1 2 (.cut 2 1 1 (.tip 0 6) (.cut 1 2 1 (.tip 7 7) (.tip 0 7))) (.tip 0 6))
private theorem block324_ok : walk ⟨⟨9,1,6⟩,⟨17,3,12⟩,⟨17,2,13⟩⟩ block324 = true :=
  by decide +kernel

private def block325 : Plan := (.cut 1 4 1 (.tip 0 6) (.cut 1 1 1 (.cut 2 1 2 (.tip 0 7) (.tip 7 7)) (.tip 0 6)))
private theorem block325_ok : walk ⟨⟨17,3,12⟩,⟨4,1,3⟩,⟨17,2,13⟩⟩ block325 = true :=
  by decide +kernel

private def block326 : Plan := .cut 2 1 2 block324 block325
private theorem block326_ok : walk ⟨⟨4,1,3⟩,⟨17,2,13⟩,⟨9,1,6⟩⟩ block326 = true :=
  combine (by decide) block324_ok block325_ok

private def block327 : Plan := (.cut 2 1 1 (.tip 0 6) (.cut 1 2 1 (.tip 7 7) (.cut 1 1 1 (.cut 2 1 2 (.tip 7 8) (.tip 0 8)) (.tip 7 7))))
private theorem block327_ok : walk ⟨⟨17,2,13⟩,⟨35,2,27⟩,⟨18,1,13⟩⟩ block327 = true :=
  by decide +kernel

private def block328 : Plan := (.tip 0 6)
private theorem block328_ok : walk ⟨⟨35,2,27⟩,⟨9,0,7⟩,⟨18,1,13⟩⟩ block328 = true :=
  by decide +kernel

private def block329 : Plan := .cut 2 1 2 block327 block328
private theorem block329_ok : walk ⟨⟨9,0,7⟩,⟨18,1,13⟩,⟨17,2,13⟩⟩ block329 = true :=
  combine (by decide) block327_ok block328_ok

private def block330 : Plan := (.tip 0 6)
private theorem block330_ok : walk ⟨⟨9,1,6⟩,⟨35,4,25⟩,⟨18,1,13⟩⟩ block330 = true :=
  by decide +kernel

private def block331 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 7 9) (.tip 0 9)) (.tip 7 8))
private theorem block331_ok : walk ⟨⟨69,8,51⟩,⟨139,14,103⟩,⟨70,7,51⟩⟩ block331 = true :=
  by decide +kernel

private def block332 : Plan := (.cut 1 2 1 (.tip 7 8) (.cut 1 2 1 (.tip 0 9) (.tip 7 9)))
private theorem block332_ok : walk ⟨⟨139,14,103⟩,⟨35,3,26⟩,⟨70,7,51⟩⟩ block332 = true :=
  by decide +kernel

private def block333 : Plan := .cut 2 1 2 block331 block332
private theorem block333_ok : walk ⟨⟨35,3,26⟩,⟨70,7,51⟩,⟨69,8,51⟩⟩ block333 = true :=
  combine (by decide) block331_ok block332_ok

private def block334 : Plan := (.tip 0 7)
private theorem block334_ok : walk ⟨⟨70,7,51⟩,⟨35,4,25⟩,⟨69,8,51⟩⟩ block334 = true :=
  by decide +kernel

private def block335 : Plan := .cut 2 1 1 block333 block334
private theorem block335_ok : walk ⟨⟨35,4,25⟩,⟨69,8,51⟩,⟨35,3,26⟩⟩ block335 = true :=
  combine (by decide) block333_ok block334_ok

private def block336 : Plan := (.tip 7 7)
private theorem block336_ok : walk ⟨⟨69,8,51⟩,⟨17,2,13⟩,⟨35,3,26⟩⟩ block336 = true :=
  by decide +kernel

private def block337 : Plan := .cut 2 1 2 block335 block336
private theorem block337_ok : walk ⟨⟨17,2,13⟩,⟨35,3,26⟩,⟨35,4,25⟩⟩ block337 = true :=
  combine (by decide) block335_ok block336_ok

private def block338 : Plan := (.tip 0 6)
private theorem block338_ok : walk ⟨⟨35,3,26⟩,⟨18,1,13⟩,⟨35,4,25⟩⟩ block338 = true :=
  by decide +kernel

private def block339 : Plan := .cut 1 1 1 block337 block338
private theorem block339_ok : walk ⟨⟨35,4,25⟩,⟨17,2,13⟩,⟨18,1,13⟩⟩ block339 = true :=
  combine (by decide) block337_ok block338_ok

private def block340 : Plan := .cut 1 2 1 block330 block339
private theorem block340_ok : walk ⟨⟨18,1,13⟩,⟨9,1,6⟩,⟨17,2,13⟩⟩ block340 = true :=
  combine (by decide) block330_ok block339_ok

private def block341 : Plan := .cut 1 1 1 block329 block340
private theorem block341_ok : walk ⟨⟨17,2,13⟩,⟨9,0,7⟩,⟨9,1,6⟩⟩ block341 = true :=
  combine (by decide) block329_ok block340_ok

private def block342 : Plan := .cut 1 2 1 block326 block341
private theorem block342_ok : walk ⟨⟨9,1,6⟩,⟨4,1,3⟩,⟨9,0,7⟩⟩ block342 = true :=
  combine (by decide) block326_ok block341_ok

private def block343 : Plan := .cut 1 1 1 block323 block342
private theorem block343_ok : walk ⟨⟨9,0,7⟩,⟨5,0,3⟩,⟨4,1,3⟩⟩ block343 = true :=
  combine (by decide) block323_ok block342_ok

private def block344 : Plan := .cut 1 4 1 block322 block343
private theorem block344_ok : walk ⟨⟨4,1,3⟩,⟨1,0,1⟩,⟨5,0,3⟩⟩ block344 = true :=
  combine (by decide) block322_ok block343_ok

private def block345 : Plan := .cut 2 1 2 block303 block344
private theorem block345_ok : walk ⟨⟨1,0,1⟩,⟨5,0,3⟩,⟨2,1,1⟩⟩ block345 = true :=
  combine (by decide) block303_ok block344_ok

private def block346 : Plan := (.tip 0 3)
private theorem block346_ok : walk ⟨⟨5,0,3⟩,⟨3,0,1⟩,⟨2,1,1⟩⟩ block346 = true :=
  by decide +kernel

private def block347 : Plan := .cut 1 2 1 block345 block346
private theorem block347_ok : walk ⟨⟨2,1,1⟩,⟨1,0,1⟩,⟨3,0,1⟩⟩ block347 = true :=
  combine (by decide) block345_ok block346_ok

private def block348 : Plan := .cut 2 1 1 block302 block347
private theorem block348_ok : walk ⟨⟨1,0,1⟩,⟨3,0,1⟩,⟨1,1,0⟩⟩ block348 = true :=
  combine (by decide) block302_ok block347_ok

private def block349 : Plan := (.tip 0 2)
private theorem block349_ok : walk ⟨⟨3,0,1⟩,⟨1,0,0⟩,⟨1,1,0⟩⟩ block349 = true :=
  by decide +kernel

private def block350 : Plan := .cut 2 1 2 block348 block349
private theorem block350_ok : walk ⟨⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,1⟩⟩ block350 = true :=
  combine (by decide) block348_ok block349_ok

private def block351 : Plan := (.tip 0 2)
private theorem block351_ok : walk ⟨⟨0,1,0⟩,⟨1,2,1⟩,⟨1,1,0⟩⟩ block351 = true :=
  by decide +kernel

private def block352 : Plan := (.tip 0 2)
private theorem block352_ok : walk ⟨⟨1,2,1⟩,⟨3,2,3⟩,⟨2,1,1⟩⟩ block352 = true :=
  by decide +kernel

private def block353 : Plan := (.tip 0 3)
private theorem block353_ok : walk ⟨⟨3,2,3⟩,⟨7,2,7⟩,⟨4,1,3⟩⟩ block353 = true :=
  by decide +kernel

private def block354 : Plan := (.cut 2 1 1 (.tip 6 6) (.cut 1 2 1 (.tip 4 7) (.tip 6 7)))
private theorem block354_ok : walk ⟨⟨31,4,29⟩,⟨61,10,57⟩,⟨30,5,29⟩⟩ block354 = true :=
  by decide +kernel

private def block355 : Plan := (.cut 1 2 1 (.cut 2 1 4 (.tip 7 7) (.cut 1 4 1 (.tip 0 7) (.tip 7 7))) (.tip 7 6))
private theorem block355_ok : walk ⟨⟨61,10,57⟩,⟨15,3,14⟩,⟨30,5,29⟩⟩ block355 = true :=
  by decide +kernel

private def block356 : Plan := .cut 2 1 2 block354 block355
private theorem block356_ok : walk ⟨⟨15,3,14⟩,⟨30,5,29⟩,⟨31,4,29⟩⟩ block356 = true :=
  combine (by decide) block354_ok block355_ok

private def block357 : Plan := (.cut 2 1 2 (.cut 2 1 2 (.tip 2 7) (.tip 6 7)) (.tip 1 6))
private theorem block357_ok : walk ⟨⟨15,2,15⟩,⟨61,8,59⟩,⟨30,5,29⟩⟩ block357 = true :=
  by decide +kernel

private def block358 : Plan := (.cut 1 1 1 (.tip 14 6) (.cut 1 2 1 (.tip 6 7) (.tip 2 7)))
private theorem block358_ok : walk ⟨⟨61,8,59⟩,⟨31,4,29⟩,⟨30,5,29⟩⟩ block358 = true :=
  by decide +kernel

private def block359 : Plan := .cut 1 2 1 block357 block358
private theorem block359_ok : walk ⟨⟨30,5,29⟩,⟨15,2,15⟩,⟨31,4,29⟩⟩ block359 = true :=
  combine (by decide) block357_ok block358_ok

private def block360 : Plan := .cut 2 1 1 block356 block359
private theorem block360_ok : walk ⟨⟨15,2,15⟩,⟨31,4,29⟩,⟨15,3,14⟩⟩ block360 = true :=
  combine (by decide) block356_ok block359_ok

private def block361 : Plan := (.cut 2 1 4 (.cut 2 1 1 (.tip 5 6) (.tip 4 6)) (.tip 5 6))
private theorem block361_ok : walk ⟨⟨8,1,7⟩,⟨31,5,28⟩,⟨31,4,29⟩⟩ block361 = true :=
  by decide +kernel

private def block362 : Plan := (.cut 2 1 2 (.tip 7 6) (.cut 1 4 1 (.tip 0 7) (.tip 7 7)))
private theorem block362_ok : walk ⟨⟨15,3,14⟩,⟨61,10,57⟩,⟨31,5,28⟩⟩ block362 = true :=
  by decide +kernel

private def block363 : Plan := (.cut 1 1 1 (.cut 2 1 2 (.tip 6 7) (.tip 4 7)) (.tip 6 6))
private theorem block363_ok : walk ⟨⟨61,10,57⟩,⟨31,4,29⟩,⟨31,5,28⟩⟩ block363 = true :=
  by decide +kernel

private def block364 : Plan := .cut 1 2 1 block362 block363
private theorem block364_ok : walk ⟨⟨31,5,28⟩,⟨15,3,14⟩,⟨31,4,29⟩⟩ block364 = true :=
  combine (by decide) block362_ok block363_ok

private def block365 : Plan := .cut 1 2 1 block361 block364
private theorem block365_ok : walk ⟨⟨31,4,29⟩,⟨8,1,7⟩,⟨15,3,14⟩⟩ block365 = true :=
  combine (by decide) block361_ok block364_ok

private def block366 : Plan := .cut 2 1 2 block360 block365
private theorem block366_ok : walk ⟨⟨8,1,7⟩,⟨15,3,14⟩,⟨15,2,15⟩⟩ block366 = true :=
  combine (by decide) block360_ok block365_ok

private def block367 : Plan := (.tip 0 5)
private theorem block367_ok : walk ⟨⟨7,2,7⟩,⟨29,6,29⟩,⟨15,3,14⟩⟩ block367 = true :=
  by decide +kernel

private def block368 : Plan := (.cut 2 1 1 (.tip 7 6) (.cut 1 2 1 (.cut 2 1 2 (.tip 7 7) (.cut 1 4 1 (.tip 0 8) (.tip 7 8))) (.tip 7 7)))
private theorem block368_ok : walk ⟨⟨29,6,29⟩,⟨59,10,59⟩,⟨30,5,29⟩⟩ block368 = true :=
  by decide +kernel

private def block369 : Plan := (.cut 1 2 1 (.cut 2 1 4 (.tip 6 7) (.tip 1 7)) (.tip 6 6))
private theorem block369_ok : walk ⟨⟨59,10,59⟩,⟨15,2,15⟩,⟨30,5,29⟩⟩ block369 = true :=
  by decide +kernel

private def block370 : Plan := .cut 2 1 2 block368 block369
private theorem block370_ok : walk ⟨⟨15,2,15⟩,⟨30,5,29⟩,⟨29,6,29⟩⟩ block370 = true :=
  combine (by decide) block368_ok block369_ok

private def block371 : Plan := (.cut 2 1 2 (.cut 2 1 1 (.tip 7 7) (.cut 1 2 1 (.tip 0 8) (.tip 7 8))) (.tip 7 7))
private theorem block371_ok : walk ⟨⟨30,5,29⟩,⟨60,11,57⟩,⟨59,12,57⟩⟩ block371 = true :=
  by decide +kernel

private def block372 : Plan := (.cut 2 1 4 (.cut 2 1 2 (.tip 0 8) (.tip 7 8)) (.tip 0 7))
private theorem block372_ok : walk ⟨⟨15,3,14⟩,⟨119,24,113⟩,⟨60,11,57⟩⟩ block372 = true :=
  by decide +kernel

private def block373 : Plan := (.cut 1 1 1 (.tip 0 7) (.cut 1 2 1 (.tip 7 8) (.tip 0 8)))
private theorem block373_ok : walk ⟨⟨119,24,113⟩,⟨59,12,57⟩,⟨60,11,57⟩⟩ block373 = true :=
  by decide +kernel

private def block374 : Plan := .cut 1 4 1 block372 block373
private theorem block374_ok : walk ⟨⟨60,11,57⟩,⟨15,3,14⟩,⟨59,12,57⟩⟩ block374 = true :=
  combine (by decide) block372_ok block373_ok

private def block375 : Plan := .cut 2 1 2 block371 block374
private theorem block375_ok : walk ⟨⟨15,3,14⟩,⟨59,12,57⟩,⟨30,5,29⟩⟩ block375 = true :=
  combine (by decide) block371_ok block374_ok

private def block376 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 0 8) (.tip 7 8)) (.tip 0 7))
private theorem block376_ok : walk ⟨⟨59,12,57⟩,⟨117,24,115⟩,⟨59,11,58⟩⟩ block376 = true :=
  by decide +kernel

private def block377 : Plan := (.cut 1 2 1 (.tip 0 7) (.cut 1 2 1 (.tip 7 8) (.tip 0 8)))
private theorem block377_ok : walk ⟨⟨117,24,115⟩,⟨29,6,29⟩,⟨59,11,58⟩⟩ block377 = true :=
  by decide +kernel

private def block378 : Plan := .cut 2 1 2 block376 block377
private theorem block378_ok : walk ⟨⟨29,6,29⟩,⟨59,11,58⟩,⟨59,12,57⟩⟩ block378 = true :=
  combine (by decide) block376_ok block377_ok

private def block379 : Plan := (.cut 1 2 1 (.tip 7 7) (.cut 1 1 1 (.cut 2 1 2 (.tip 7 8) (.tip 0 8)) (.tip 7 7)))
private theorem block379_ok : walk ⟨⟨59,11,58⟩,⟨30,5,29⟩,⟨59,12,57⟩⟩ block379 = true :=
  by decide +kernel

private def block380 : Plan := .cut 1 1 1 block378 block379
private theorem block380_ok : walk ⟨⟨59,12,57⟩,⟨29,6,29⟩,⟨30,5,29⟩⟩ block380 = true :=
  combine (by decide) block378_ok block379_ok

private def block381 : Plan := .cut 1 2 1 block375 block380
private theorem block381_ok : walk ⟨⟨30,5,29⟩,⟨15,3,14⟩,⟨29,6,29⟩⟩ block381 = true :=
  combine (by decide) block375_ok block380_ok

private def block382 : Plan := .cut 1 1 1 block370 block381
private theorem block382_ok : walk ⟨⟨29,6,29⟩,⟨15,2,15⟩,⟨15,3,14⟩⟩ block382 = true :=
  combine (by decide) block370_ok block381_ok

private def block383 : Plan := .cut 1 2 1 block367 block382
private theorem block383_ok : walk ⟨⟨15,3,14⟩,⟨7,2,7⟩,⟨15,2,15⟩⟩ block383 = true :=
  combine (by decide) block367_ok block382_ok

private def block384 : Plan := .cut 2 1 1 block366 block383
private theorem block384_ok : walk ⟨⟨7,2,7⟩,⟨15,2,15⟩,⟨8,1,7⟩⟩ block384 = true :=
  combine (by decide) block366_ok block383_ok

private def block385 : Plan := (.tip 5 5)
private theorem block385_ok : walk ⟨⟨16,1,15⟩,⟨31,3,30⟩,⟨31,2,31⟩⟩ block385 = true :=
  by decide +kernel

private def block386 : Plan := (.tip 3 8)
private theorem block386_ok : walk ⟨⟨123,12,121⟩,⟨245,26,241⟩,⟨122,13,121⟩⟩ block386 = true :=
  by decide +kernel

private def block387 : Plan := (.tip 1 9)
private theorem block387_ok : walk ⟨⟨245,26,241⟩,⟨489,54,481⟩,⟨244,27,241⟩⟩ block387 = true :=
  by decide +kernel

private def block388 : Plan := (.cut 1 4 1 (.tip 19 9) (.cut 1 2 1 (.cut 2 1 2 (.tip 19 10) (.cut 1 4 1 (.tip 18 11) (.tip 19 11))) (.tip 19 10)))
private theorem block388_ok : walk ⟨⟨489,54,481⟩,⟨61,7,60⟩,⟨244,27,241⟩⟩ block388 = true :=
  by decide +kernel

private def block389 : Plan := .cut 2 1 4 block387 block388
private theorem block389_ok : walk ⟨⟨61,7,60⟩,⟨244,27,241⟩,⟨245,26,241⟩⟩ block389 = true :=
  combine (by decide) block387_ok block388_ok

private def block390 : Plan := (.tip 1 8)
private theorem block390_ok : walk ⟨⟨244,27,241⟩,⟨122,13,121⟩,⟨245,26,241⟩⟩ block390 = true :=
  by decide +kernel

private def block391 : Plan := .cut 1 2 1 block389 block390
private theorem block391_ok : walk ⟨⟨245,26,241⟩,⟨61,7,60⟩,⟨122,13,121⟩⟩ block391 = true :=
  combine (by decide) block389_ok block390_ok

private def block392 : Plan := .cut 2 1 2 block386 block391
private theorem block392_ok : walk ⟨⟨61,7,60⟩,⟨122,13,121⟩,⟨123,12,121⟩⟩ block392 = true :=
  combine (by decide) block386_ok block391_ok

private def block393 : Plan := (.tip 3 7)
private theorem block393_ok : walk ⟨⟨122,13,121⟩,⟨61,6,61⟩,⟨123,12,121⟩⟩ block393 = true :=
  by decide +kernel

private def block394 : Plan := .cut 2 1 1 block392 block393
private theorem block394_ok : walk ⟨⟨61,6,61⟩,⟨123,12,121⟩,⟨61,7,60⟩⟩ block394 = true :=
  combine (by decide) block392_ok block393_ok

private def block395 : Plan := (.cut 1 2 1 (.tip 3 7) (.cut 1 2 1 (.cut 2 1 2 (.tip 1 8) (.cut 1 4 1 (.tip 19 9) (.tip 1 9))) (.tip 3 8)))
private theorem block395_ok : walk ⟨⟨123,12,121⟩,⟨31,3,30⟩,⟨61,7,60⟩⟩ block395 = true :=
  by decide +kernel

private def block396 : Plan := .cut 2 1 2 block394 block395
private theorem block396_ok : walk ⟨⟨31,3,30⟩,⟨61,7,60⟩,⟨61,6,61⟩⟩ block396 = true :=
  combine (by decide) block394_ok block395_ok

private def block397 : Plan := (.tip 18 8)
private theorem block397_ok : walk ⟨⟨121,14,121⟩,⟨243,28,241⟩,⟨121,15,120⟩⟩ block397 = true :=
  by decide +kernel

private def block398 : Plan := (.tip 18 9)
private theorem block398_ok : walk ⟨⟨243,28,241⟩,⟨487,56,481⟩,⟨243,29,240⟩⟩ block398 = true :=
  by decide +kernel

private def block399 : Plan := (.cut 2 1 8 (.cut 2 1 1 (.tip 19 10) (.cut 1 2 1 (.tip 18 11) (.tip 19 11))) (.tip 19 10))
private theorem block399_ok : walk ⟨⟨61,7,60⟩,⟨487,57,480⟩,⟨487,56,481⟩⟩ block399 = true :=
  by decide +kernel

private def block400 : Plan := (.cut 2 1 2 (.cut 2 1 2 (.tip 18 11) (.tip 19 11)) (.tip 18 10))
private theorem block400_ok : walk ⟨⟨243,29,240⟩,⟨973,114,961⟩,⟨487,57,480⟩⟩ block400 = true :=
  by decide +kernel

private def block401 : Plan := (.cut 1 1 1 (.tip 18 10) (.cut 1 2 1 (.tip 19 11) (.tip 18 11)))
private theorem block401_ok : walk ⟨⟨973,114,961⟩,⟨487,56,481⟩,⟨487,57,480⟩⟩ block401 = true :=
  by decide +kernel

private def block402 : Plan := .cut 1 2 1 block400 block401
private theorem block402_ok : walk ⟨⟨487,57,480⟩,⟨243,29,240⟩,⟨487,56,481⟩⟩ block402 = true :=
  combine (by decide) block400_ok block401_ok

private def block403 : Plan := .cut 1 4 1 block399 block402
private theorem block403_ok : walk ⟨⟨487,56,481⟩,⟨61,7,60⟩,⟨243,29,240⟩⟩ block403 = true :=
  combine (by decide) block399_ok block402_ok

private def block404 : Plan := .cut 2 1 4 block398 block403
private theorem block404_ok : walk ⟨⟨61,7,60⟩,⟨243,29,240⟩,⟨243,28,241⟩⟩ block404 = true :=
  combine (by decide) block398_ok block403_ok

private def block405 : Plan := (.tip 18 8)
private theorem block405_ok : walk ⟨⟨243,29,240⟩,⟨121,15,120⟩,⟨243,28,241⟩⟩ block405 = true :=
  by decide +kernel

private def block406 : Plan := .cut 1 2 1 block404 block405
private theorem block406_ok : walk ⟨⟨243,28,241⟩,⟨61,7,60⟩,⟨121,15,120⟩⟩ block406 = true :=
  combine (by decide) block404_ok block405_ok

private def block407 : Plan := .cut 2 1 2 block397 block406
private theorem block407_ok : walk ⟨⟨61,7,60⟩,⟨121,15,120⟩,⟨121,14,121⟩⟩ block407 = true :=
  combine (by decide) block397_ok block406_ok

private def block408 : Plan := (.tip 18 7)
private theorem block408_ok : walk ⟨⟨121,15,120⟩,⟨15,2,15⟩,⟨121,14,121⟩⟩ block408 = true :=
  by decide +kernel

private def block409 : Plan := .cut 2 1 4 block407 block408
private theorem block409_ok : walk ⟨⟨15,2,15⟩,⟨121,14,121⟩,⟨61,7,60⟩⟩ block409 = true :=
  combine (by decide) block407_ok block408_ok

private def block410 : Plan := (.cut 2 1 2 (.cut 2 1 1 (.tip 1 8) (.cut 1 2 1 (.tip 18 9) (.tip 1 9))) (.tip 3 8))
private theorem block410_ok : walk ⟨⟨61,6,61⟩,⟨122,13,121⟩,⟨121,14,121⟩⟩ block410 = true :=
  by decide +kernel

private def block411 : Plan := (.cut 2 1 2 (.tip 18 9) (.tip 1 9))
private theorem block411_ok : walk ⟨⟨122,13,121⟩,⟨244,27,241⟩,⟨243,28,241⟩⟩ block411 = true :=
  by decide +kernel

private def block412 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 18 11) (.tip 19 11)) (.tip 18 10))
private theorem block412_ok : walk ⟨⟨487,56,481⟩,⟨975,110,963⟩,⟨488,55,481⟩⟩ block412 = true :=
  by decide +kernel

private def block413 : Plan := (.cut 1 2 1 (.tip 18 10) (.cut 1 2 1 (.tip 19 11) (.tip 18 11)))
private theorem block413_ok : walk ⟨⟨975,110,963⟩,⟨244,27,241⟩,⟨488,55,481⟩⟩ block413 = true :=
  by decide +kernel

private def block414 : Plan := .cut 2 1 2 block412 block413
private theorem block414_ok : walk ⟨⟨244,27,241⟩,⟨488,55,481⟩,⟨487,56,481⟩⟩ block414 = true :=
  combine (by decide) block412_ok block413_ok

private def block415 : Plan := (.cut 1 8 1 (.tip 19 10) (.cut 1 1 1 (.cut 2 1 2 (.tip 19 11) (.tip 18 11)) (.tip 19 10)))
private theorem block415_ok : walk ⟨⟨488,55,481⟩,⟨61,7,60⟩,⟨487,56,481⟩⟩ block415 = true :=
  by decide +kernel

private def block416 : Plan := .cut 2 1 4 block414 block415
private theorem block416_ok : walk ⟨⟨61,7,60⟩,⟨487,56,481⟩,⟨244,27,241⟩⟩ block416 = true :=
  combine (by decide) block414_ok block415_ok

private def block417 : Plan := (.tip 18 9)
private theorem block417_ok : walk ⟨⟨487,56,481⟩,⟨243,28,241⟩,⟨244,27,241⟩⟩ block417 = true :=
  by decide +kernel

private def block418 : Plan := .cut 1 4 1 block416 block417
private theorem block418_ok : walk ⟨⟨244,27,241⟩,⟨61,7,60⟩,⟨243,28,241⟩⟩ block418 = true :=
  combine (by decide) block416_ok block417_ok

private def block419 : Plan := .cut 2 1 2 block411 block418
private theorem block419_ok : walk ⟨⟨61,7,60⟩,⟨243,28,241⟩,⟨122,13,121⟩⟩ block419 = true :=
  combine (by decide) block411_ok block418_ok

private def block420 : Plan := (.cut 1 1 1 (.tip 18 8) (.cut 1 2 1 (.tip 1 9) (.tip 18 9)))
private theorem block420_ok : walk ⟨⟨243,28,241⟩,⟨121,14,121⟩,⟨122,13,121⟩⟩ block420 = true :=
  by decide +kernel

private def block421 : Plan := .cut 1 2 1 block419 block420
private theorem block421_ok : walk ⟨⟨122,13,121⟩,⟨61,7,60⟩,⟨121,14,121⟩⟩ block421 = true :=
  combine (by decide) block419_ok block420_ok

private def block422 : Plan := .cut 1 1 1 block410 block421
private theorem block422_ok : walk ⟨⟨121,14,121⟩,⟨61,6,61⟩,⟨61,7,60⟩⟩ block422 = true :=
  combine (by decide) block410_ok block421_ok

private def block423 : Plan := .cut 1 4 1 block409 block422
private theorem block423_ok : walk ⟨⟨61,7,60⟩,⟨15,2,15⟩,⟨61,6,61⟩⟩ block423 = true :=
  combine (by decide) block409_ok block422_ok

private def block424 : Plan := .cut 2 1 2 block396 block423
private theorem block424_ok : walk ⟨⟨15,2,15⟩,⟨61,6,61⟩,⟨31,3,30⟩⟩ block424 = true :=
  combine (by decide) block396_ok block423_ok

private def block425 : Plan := (.tip 5 6)
private theorem block425_ok : walk ⟨⟨61,6,61⟩,⟨31,2,31⟩,⟨31,3,30⟩⟩ block425 = true :=
  by decide +kernel

private def block426 : Plan := .cut 1 2 1 block424 block425
private theorem block426_ok : walk ⟨⟨31,3,30⟩,⟨15,2,15⟩,⟨31,2,31⟩⟩ block426 = true :=
  combine (by decide) block424_ok block425_ok

private def block427 : Plan := .cut 2 1 1 block385 block426
private theorem block427_ok : walk ⟨⟨15,2,15⟩,⟨31,2,31⟩,⟨16,1,15⟩⟩ block427 = true :=
  combine (by decide) block385_ok block426_ok

private def block428 : Plan := (.tip 0 5)
private theorem block428_ok : walk ⟨⟨31,2,31⟩,⟨1,0,1⟩,⟨16,1,15⟩⟩ block428 = true :=
  by decide +kernel

private def block429 : Plan := .cut 2 1 16 block427 block428
private theorem block429_ok : walk ⟨⟨1,0,1⟩,⟨16,1,15⟩,⟨15,2,15⟩⟩ block429 = true :=
  combine (by decide) block427_ok block428_ok

private def block430 : Plan := (.cut 2 1 2 (.cut 2 1 1 (.tip 13 6) (.cut 1 2 1 (.tip 12 7) (.tip 12 7))) (.tip 6 6))
private theorem block430_ok : walk ⟨⟨16,1,15⟩,⟨32,3,29⟩,⟨31,4,29⟩⟩ block430 = true :=
  by decide +kernel

private def block431 : Plan := (.cut 1 4 1 (.tip 13 6) (.tip 12 6))
private theorem block431_ok : walk ⟨⟨32,3,29⟩,⟨8,1,7⟩,⟨31,4,29⟩⟩ block431 = true :=
  by decide +kernel

private def block432 : Plan := .cut 2 1 2 block430 block431
private theorem block432_ok : walk ⟨⟨8,1,7⟩,⟨31,4,29⟩,⟨16,1,15⟩⟩ block432 = true :=
  combine (by decide) block430_ok block431_ok

private def block433 : Plan := (.cut 2 1 1 (.tip 14 7) (.cut 1 2 1 (.tip 14 8) (.tip 14 8)))
private theorem block433_ok : walk ⟨⟨61,8,59⟩,⟨123,14,119⟩,⟨62,7,59⟩⟩ block433 = true :=
  by decide +kernel

private def block434 : Plan := (.cut 1 2 1 (.cut 2 1 4 (.cut 2 1 1 (.tip 2 8) (.cut 1 2 1 (.tip 14 9) (.tip 2 9))) (.tip 4 8)) (.tip 14 7))
private theorem block434_ok : walk ⟨⟨123,14,119⟩,⟨31,3,30⟩,⟨62,7,59⟩⟩ block434 = true :=
  by decide +kernel

private def block435 : Plan := .cut 2 1 2 block433 block434
private theorem block435_ok : walk ⟨⟨31,3,30⟩,⟨62,7,59⟩,⟨61,8,59⟩⟩ block435 = true :=
  combine (by decide) block433_ok block434_ok

private def block436 : Plan := (.tip 14 6)
private theorem block436_ok : walk ⟨⟨62,7,59⟩,⟨31,4,29⟩,⟨61,8,59⟩⟩ block436 = true :=
  by decide +kernel

private def block437 : Plan := .cut 2 1 1 block435 block436
private theorem block437_ok : walk ⟨⟨31,4,29⟩,⟨61,8,59⟩,⟨31,3,30⟩⟩ block437 = true :=
  combine (by decide) block435_ok block436_ok

private def block438 : Plan := (.tip 19 7)
private theorem block438_ok : walk ⟨⟨61,8,59⟩,⟨121,16,119⟩,⟨61,7,60⟩⟩ block438 = true :=
  by decide +kernel

private def block439 : Plan := (.tip 18 8)
private theorem block439_ok : walk ⟨⟨121,15,120⟩,⟨242,31,239⟩,⟨241,32,239⟩⟩ block439 = true :=
  by decide +kernel

private def block440 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 18 11) (.tip 19 11)) (.tip 18 10))
private theorem block440_ok : walk ⟨⟨483,64,477⟩,⟨967,126,955⟩,⟨484,63,477⟩⟩ block440 = true :=
  by decide +kernel

private def block441 : Plan := (.cut 1 2 1 (.tip 18 10) (.cut 1 2 1 (.tip 19 11) (.tip 18 11)))
private theorem block441_ok : walk ⟨⟨967,126,955⟩,⟨242,31,239⟩,⟨484,63,477⟩⟩ block441 = true :=
  by decide +kernel

private def block442 : Plan := .cut 2 1 2 block440 block441
private theorem block442_ok : walk ⟨⟨242,31,239⟩,⟨484,63,477⟩,⟨483,64,477⟩⟩ block442 = true :=
  combine (by decide) block440_ok block441_ok

private def block443 : Plan := (.cut 1 4 1 (.tip 19 10) (.cut 1 1 1 (.cut 2 1 2 (.tip 19 11) (.tip 18 11)) (.tip 19 10)))
private theorem block443_ok : walk ⟨⟨484,63,477⟩,⟨121,16,119⟩,⟨483,64,477⟩⟩ block443 = true :=
  by decide +kernel

private def block444 : Plan := .cut 2 1 2 block442 block443
private theorem block444_ok : walk ⟨⟨121,16,119⟩,⟨483,64,477⟩,⟨242,31,239⟩⟩ block444 = true :=
  combine (by decide) block442_ok block443_ok

private def block445 : Plan := (.tip 18 9)
private theorem block445_ok : walk ⟨⟨483,64,477⟩,⟨241,32,239⟩,⟨242,31,239⟩⟩ block445 = true :=
  by decide +kernel

private def block446 : Plan := .cut 1 2 1 block444 block445
private theorem block446_ok : walk ⟨⟨242,31,239⟩,⟨121,16,119⟩,⟨241,32,239⟩⟩ block446 = true :=
  combine (by decide) block444_ok block445_ok

private def block447 : Plan := .cut 2 1 1 block439 block446
private theorem block447_ok : walk ⟨⟨121,16,119⟩,⟨241,32,239⟩,⟨121,15,120⟩⟩ block447 = true :=
  combine (by decide) block439_ok block446_ok

private def block448 : Plan := (.tip 18 8)
private theorem block448_ok : walk ⟨⟨241,32,239⟩,⟨15,2,15⟩,⟨121,15,120⟩⟩ block448 = true :=
  by decide +kernel

private def block449 : Plan := .cut 2 1 8 block447 block448
private theorem block449_ok : walk ⟨⟨15,2,15⟩,⟨121,15,120⟩,⟨121,16,119⟩⟩ block449 = true :=
  combine (by decide) block447_ok block448_ok

private def block450 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 18 11) (.tip 19 11)) (.tip 18 10))
private theorem block450_ok : walk ⟨⟨485,60,479⟩,⟨971,118,959⟩,⟨486,59,479⟩⟩ block450 = true :=
  by decide +kernel

private def block451 : Plan := (.cut 1 2 1 (.tip 18 10) (.cut 1 2 1 (.tip 19 11) (.tip 18 11)))
private theorem block451_ok : walk ⟨⟨971,118,959⟩,⟨243,29,240⟩,⟨486,59,479⟩⟩ block451 = true :=
  by decide +kernel

private def block452 : Plan := .cut 2 1 2 block450 block451
private theorem block452_ok : walk ⟨⟨243,29,240⟩,⟨486,59,479⟩,⟨485,60,479⟩⟩ block452 = true :=
  combine (by decide) block450_ok block451_ok

private def block453 : Plan := (.cut 1 2 1 (.tip 19 10) (.cut 1 1 1 (.cut 2 1 2 (.tip 19 11) (.tip 18 11)) (.tip 19 10)))
private theorem block453_ok : walk ⟨⟨486,59,479⟩,⟨243,30,239⟩,⟨485,60,479⟩⟩ block453 = true :=
  by decide +kernel

private def block454 : Plan := .cut 2 1 1 block452 block453
private theorem block454_ok : walk ⟨⟨243,30,239⟩,⟨485,60,479⟩,⟨243,29,240⟩⟩ block454 = true :=
  combine (by decide) block452_ok block453_ok

private def block455 : Plan := (.tip 18 9)
private theorem block455_ok : walk ⟨⟨485,60,479⟩,⟨121,15,120⟩,⟨243,29,240⟩⟩ block455 = true :=
  by decide +kernel

private def block456 : Plan := .cut 2 1 2 block454 block455
private theorem block456_ok : walk ⟨⟨121,15,120⟩,⟨243,29,240⟩,⟨243,30,239⟩⟩ block456 = true :=
  combine (by decide) block454_ok block455_ok

private def block457 : Plan := (.cut 2 1 4 (.cut 2 1 2 (.tip 19 10) (.cut 1 2 1 (.cut 2 1 4 (.tip 19 11) (.tip 18 11)) (.tip 19 10))) (.tip 19 9))
private theorem block457_ok : walk ⟨⟨61,7,60⟩,⟨487,58,479⟩,⟨243,29,240⟩⟩ block457 = true :=
  by decide +kernel

private def block458 : Plan := (.cut 1 1 1 (.tip 19 9) (.cut 1 2 1 (.cut 2 1 2 (.tip 19 10) (.cut 1 4 1 (.tip 18 11) (.tip 19 11))) (.tip 19 10)))
private theorem block458_ok : walk ⟨⟨487,58,479⟩,⟨243,30,239⟩,⟨243,29,240⟩⟩ block458 = true :=
  by decide +kernel

private def block459 : Plan := .cut 1 4 1 block457 block458
private theorem block459_ok : walk ⟨⟨243,29,240⟩,⟨61,7,60⟩,⟨243,30,239⟩⟩ block459 = true :=
  combine (by decide) block457_ok block458_ok

private def block460 : Plan := .cut 2 1 2 block456 block459
private theorem block460_ok : walk ⟨⟨61,7,60⟩,⟨243,30,239⟩,⟨121,15,120⟩⟩ block460 = true :=
  combine (by decide) block456_ok block459_ok

private def block461 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 19 10) (.cut 1 2 1 (.cut 2 1 4 (.tip 19 11) (.tip 18 11)) (.tip 19 10))) (.tip 19 9))
private theorem block461_ok : walk ⟨⟨243,30,239⟩,⟨485,62,477⟩,⟨242,31,239⟩⟩ block461 = true :=
  by decide +kernel

private def block462 : Plan := (.cut 1 2 1 (.tip 19 9) (.cut 1 2 1 (.cut 2 1 2 (.tip 19 10) (.cut 1 4 1 (.tip 18 11) (.tip 19 11))) (.tip 19 10)))
private theorem block462_ok : walk ⟨⟨485,62,477⟩,⟨121,16,119⟩,⟨242,31,239⟩⟩ block462 = true :=
  by decide +kernel

private def block463 : Plan := .cut 2 1 2 block461 block462
private theorem block463_ok : walk ⟨⟨121,16,119⟩,⟨242,31,239⟩,⟨243,30,239⟩⟩ block463 = true :=
  combine (by decide) block461_ok block462_ok

private def block464 : Plan := (.tip 18 9)
private theorem block464_ok : walk ⟨⟨121,15,120⟩,⟨485,60,479⟩,⟨242,31,239⟩⟩ block464 = true :=
  by decide +kernel

private def block465 : Plan := (.cut 2 1 2 (.cut 2 1 1 (.tip 19 10) (.cut 1 2 1 (.tip 18 11) (.tip 19 11))) (.tip 19 10))
private theorem block465_ok : walk ⟨⟨243,30,239⟩,⟨485,61,478⟩,⟨485,60,479⟩⟩ block465 = true :=
  by decide +kernel

private def block466 : Plan := (.cut 2 1 2 (.cut 2 1 2 (.tip 18 11) (.tip 19 11)) (.tip 18 10))
private theorem block466_ok : walk ⟨⟨242,31,239⟩,⟨969,122,957⟩,⟨485,61,478⟩⟩ block466 = true :=
  by decide +kernel

private def block467 : Plan := (.cut 1 1 1 (.tip 18 10) (.cut 1 2 1 (.tip 19 11) (.tip 18 11)))
private theorem block467_ok : walk ⟨⟨969,122,957⟩,⟨485,60,479⟩,⟨485,61,478⟩⟩ block467 = true :=
  by decide +kernel

private def block468 : Plan := .cut 1 2 1 block466 block467
private theorem block468_ok : walk ⟨⟨485,61,478⟩,⟨242,31,239⟩,⟨485,60,479⟩⟩ block468 = true :=
  combine (by decide) block466_ok block467_ok

private def block469 : Plan := .cut 1 1 1 block465 block468
private theorem block469_ok : walk ⟨⟨485,60,479⟩,⟨243,30,239⟩,⟨242,31,239⟩⟩ block469 = true :=
  combine (by decide) block465_ok block468_ok

private def block470 : Plan := .cut 1 2 1 block464 block469
private theorem block470_ok : walk ⟨⟨242,31,239⟩,⟨121,15,120⟩,⟨243,30,239⟩⟩ block470 = true :=
  combine (by decide) block464_ok block469_ok

private def block471 : Plan := .cut 1 1 1 block463 block470
private theorem block471_ok : walk ⟨⟨243,30,239⟩,⟨121,16,119⟩,⟨121,15,120⟩⟩ block471 = true :=
  combine (by decide) block463_ok block470_ok

private def block472 : Plan := .cut 1 2 1 block460 block471
private theorem block472_ok : walk ⟨⟨121,15,120⟩,⟨61,7,60⟩,⟨121,16,119⟩⟩ block472 = true :=
  combine (by decide) block460_ok block471_ok

private def block473 : Plan := .cut 1 4 1 block449 block472
private theorem block473_ok : walk ⟨⟨121,16,119⟩,⟨15,2,15⟩,⟨61,7,60⟩⟩ block473 = true :=
  combine (by decide) block449_ok block472_ok

private def block474 : Plan := .cut 2 1 4 block438 block473
private theorem block474_ok : walk ⟨⟨15,2,15⟩,⟨61,7,60⟩,⟨61,8,59⟩⟩ block474 = true :=
  combine (by decide) block438_ok block473_ok

private def block475 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 19 9) (.tip 1 9)) (.tip 19 8))
private theorem block475_ok : walk ⟨⟨123,14,119⟩,⟨245,28,239⟩,⟨123,13,120⟩⟩ block475 = true :=
  by decide +kernel

private def block476 : Plan := (.cut 1 2 1 (.tip 19 8) (.cut 1 2 1 (.tip 1 9) (.tip 19 9)))
private theorem block476_ok : walk ⟨⟨245,28,239⟩,⟨61,7,60⟩,⟨123,13,120⟩⟩ block476 = true :=
  by decide +kernel

private def block477 : Plan := .cut 2 1 2 block475 block476
private theorem block477_ok : walk ⟨⟨61,7,60⟩,⟨123,13,120⟩,⟨123,14,119⟩⟩ block477 = true :=
  combine (by decide) block475_ok block476_ok

private def block478 : Plan := (.cut 1 4 1 (.tip 3 8) (.cut 1 1 1 (.cut 2 1 2 (.tip 1 9) (.tip 19 9)) (.tip 1 8)))
private theorem block478_ok : walk ⟨⟨123,13,120⟩,⟨31,3,30⟩,⟨123,14,119⟩⟩ block478 = true :=
  by decide +kernel

private def block479 : Plan := .cut 2 1 2 block477 block478
private theorem block479_ok : walk ⟨⟨31,3,30⟩,⟨123,14,119⟩,⟨61,7,60⟩⟩ block479 = true :=
  combine (by decide) block477_ok block478_ok

private def block480 : Plan := (.tip 19 7)
private theorem block480_ok : walk ⟨⟨123,14,119⟩,⟨61,8,59⟩,⟨61,7,60⟩⟩ block480 = true :=
  by decide +kernel

private def block481 : Plan := .cut 1 2 1 block479 block480
private theorem block481_ok : walk ⟨⟨61,7,60⟩,⟨31,3,30⟩,⟨61,8,59⟩⟩ block481 = true :=
  combine (by decide) block479_ok block480_ok

private def block482 : Plan := .cut 1 2 1 block474 block481
private theorem block482_ok : walk ⟨⟨61,8,59⟩,⟨15,2,15⟩,⟨31,3,30⟩⟩ block482 = true :=
  combine (by decide) block474_ok block481_ok

private def block483 : Plan := .cut 2 1 2 block437 block482
private theorem block483_ok : walk ⟨⟨15,2,15⟩,⟨31,3,30⟩,⟨31,4,29⟩⟩ block483 = true :=
  combine (by decide) block437_ok block482_ok

private def block484 : Plan := (.cut 1 2 1 (.tip 5 6) (.cut 1 1 1 (.tip 14 6) (.cut 1 2 1 (.cut 2 1 2 (.tip 14 7) (.tip 4 7)) (.tip 14 7))))
private theorem block484_ok : walk ⟨⟨31,3,30⟩,⟨16,1,15⟩,⟨31,4,29⟩⟩ block484 = true :=
  by decide +kernel

private def block485 : Plan := .cut 1 1 1 block483 block484
private theorem block485_ok : walk ⟨⟨31,4,29⟩,⟨15,2,15⟩,⟨16,1,15⟩⟩ block485 = true :=
  combine (by decide) block483_ok block484_ok

private def block486 : Plan := .cut 1 2 1 block432 block485
private theorem block486_ok : walk ⟨⟨16,1,15⟩,⟨8,1,7⟩,⟨15,2,15⟩⟩ block486 = true :=
  combine (by decide) block432_ok block485_ok

private def block487 : Plan := .cut 1 8 1 block429 block486
private theorem block487_ok : walk ⟨⟨15,2,15⟩,⟨1,0,1⟩,⟨8,1,7⟩⟩ block487 = true :=
  combine (by decide) block429_ok block486_ok

private def block488 : Plan := .cut 2 1 8 block384 block487
private theorem block488_ok : walk ⟨⟨1,0,1⟩,⟨8,1,7⟩,⟨7,2,7⟩⟩ block488 = true :=
  combine (by decide) block384_ok block487_ok

private def block489 : Plan := (.tip 0 5)
private theorem block489_ok : walk ⟨⟨15,4,13⟩,⟨31,6,27⟩,⟨16,3,13⟩⟩ block489 = true :=
  by decide +kernel

private def block490 : Plan := (.cut 2 1 4 (.cut 2 1 1 (.tip 7 6) (.cut 1 2 1 (.tip 0 7) (.tip 7 7))) (.tip 6 6))
private theorem block490_ok : walk ⟨⟨8,1,7⟩,⟨32,5,27⟩,⟨31,6,27⟩⟩ block490 = true :=
  by decide +kernel

private def block491 : Plan := (.cut 2 1 2 (.cut 2 1 2 (.tip 0 7) (.tip 7 7)) (.tip 0 7))
private theorem block491_ok : walk ⟨⟨16,3,13⟩,⟨63,12,53⟩,⟨32,5,27⟩⟩ block491 = true :=
  by decide +kernel

private def block492 : Plan := (.cut 1 1 1 (.tip 0 6) (.cut 1 2 1 (.tip 7 7) (.tip 0 7)))
private theorem block492_ok : walk ⟨⟨63,12,53⟩,⟨31,6,27⟩,⟨32,5,27⟩⟩ block492 = true :=
  by decide +kernel

private def block493 : Plan := .cut 1 2 1 block491 block492
private theorem block493_ok : walk ⟨⟨32,5,27⟩,⟨16,3,13⟩,⟨31,6,27⟩⟩ block493 = true :=
  combine (by decide) block491_ok block492_ok

private def block494 : Plan := .cut 1 2 1 block490 block493
private theorem block494_ok : walk ⟨⟨31,6,27⟩,⟨8,1,7⟩,⟨16,3,13⟩⟩ block494 = true :=
  combine (by decide) block490_ok block493_ok

private def block495 : Plan := .cut 2 1 2 block489 block494
private theorem block495_ok : walk ⟨⟨8,1,7⟩,⟨16,3,13⟩,⟨15,4,13⟩⟩ block495 = true :=
  combine (by decide) block489_ok block494_ok

private def block496 : Plan := (.tip 0 5)
private theorem block496_ok : walk ⟨⟨16,3,13⟩,⟨4,1,3⟩,⟨15,4,13⟩⟩ block496 = true :=
  by decide +kernel

private def block497 : Plan := .cut 2 1 2 block495 block496
private theorem block497_ok : walk ⟨⟨4,1,3⟩,⟨15,4,13⟩,⟨8,1,7⟩⟩ block497 = true :=
  combine (by decide) block495_ok block496_ok

private def block498 : Plan := (.tip 0 4)
private theorem block498_ok : walk ⟨⟨7,2,7⟩,⟨15,3,14⟩,⟨15,4,13⟩⟩ block498 = true :=
  by decide +kernel

private def block499 : Plan := (.cut 2 1 1 (.cut 2 1 2 (.tip 0 7) (.tip 7 7)) (.tip 0 6))
private theorem block499_ok : walk ⟨⟨31,6,27⟩,⟨61,12,55⟩,⟨31,5,28⟩⟩ block499 = true :=
  by decide +kernel

private def block500 : Plan := (.cut 1 2 1 (.tip 0 6) (.cut 1 2 1 (.tip 7 7) (.tip 0 7)))
private theorem block500_ok : walk ⟨⟨61,12,55⟩,⟨15,3,14⟩,⟨31,5,28⟩⟩ block500 = true :=
  by decide +kernel

private def block501 : Plan := .cut 2 1 2 block499 block500
private theorem block501_ok : walk ⟨⟨15,3,14⟩,⟨31,5,28⟩,⟨31,6,27⟩⟩ block501 = true :=
  combine (by decide) block499_ok block500_ok

private def block502 : Plan := (.cut 1 4 1 (.tip 6 6) (.cut 1 1 1 (.cut 2 1 2 (.tip 7 7) (.tip 0 7)) (.tip 7 6)))
private theorem block502_ok : walk ⟨⟨31,5,28⟩,⟨8,1,7⟩,⟨31,6,27⟩⟩ block502 = true :=
  by decide +kernel

private def block503 : Plan := .cut 2 1 2 block501 block502
private theorem block503_ok : walk ⟨⟨8,1,7⟩,⟨31,6,27⟩,⟨15,3,14⟩⟩ block503 = true :=
  combine (by decide) block501_ok block502_ok

private def block504 : Plan := (.tip 0 5)
private theorem block504_ok : walk ⟨⟨31,6,27⟩,⟨15,4,13⟩,⟨15,3,14⟩⟩ block504 = true :=
  by decide +kernel

private def block505 : Plan := .cut 1 2 1 block503 block504
private theorem block505_ok : walk ⟨⟨15,3,14⟩,⟨8,1,7⟩,⟨15,4,13⟩⟩ block505 = true :=
  combine (by decide) block503_ok block504_ok

private def block506 : Plan := .cut 1 1 1 block498 block505
private theorem block506_ok : walk ⟨⟨15,4,13⟩,⟨7,2,7⟩,⟨8,1,7⟩⟩ block506 = true :=
  combine (by decide) block498_ok block505_ok

private def block507 : Plan := .cut 1 2 1 block497 block506
private theorem block507_ok : walk ⟨⟨8,1,7⟩,⟨4,1,3⟩,⟨7,2,7⟩⟩ block507 = true :=
  combine (by decide) block497_ok block506_ok

private def block508 : Plan := .cut 1 4 1 block488 block507
private theorem block508_ok : walk ⟨⟨7,2,7⟩,⟨1,0,1⟩,⟨4,1,3⟩⟩ block508 = true :=
  combine (by decide) block488_ok block507_ok

private def block509 : Plan := .cut 2 1 4 block353 block508
private theorem block509_ok : walk ⟨⟨1,0,1⟩,⟨4,1,3⟩,⟨3,2,3⟩⟩ block509 = true :=
  combine (by decide) block353_ok block508_ok

private def block510 : Plan := (.tip 0 3)
private theorem block510_ok : walk ⟨⟨4,1,3⟩,⟨2,1,1⟩,⟨3,2,3⟩⟩ block510 = true :=
  by decide +kernel

private def block511 : Plan := .cut 1 2 1 block509 block510
private theorem block511_ok : walk ⟨⟨3,2,3⟩,⟨1,0,1⟩,⟨2,1,1⟩⟩ block511 = true :=
  combine (by decide) block509_ok block510_ok

private def block512 : Plan := .cut 2 1 2 block352 block511
private theorem block512_ok : walk ⟨⟨1,0,1⟩,⟨2,1,1⟩,⟨1,2,1⟩⟩ block512 = true :=
  combine (by decide) block352_ok block511_ok

private def block513 : Plan := (.tip 0 2)
private theorem block513_ok : walk ⟨⟨2,1,1⟩,⟨1,1,0⟩,⟨1,2,1⟩⟩ block513 = true :=
  by decide +kernel

private def block514 : Plan := .cut 1 1 1 block512 block513
private theorem block514_ok : walk ⟨⟨1,2,1⟩,⟨1,0,1⟩,⟨1,1,0⟩⟩ block514 = true :=
  combine (by decide) block512_ok block513_ok

private def block515 : Plan := .cut 1 2 1 block351 block514
private theorem block515_ok : walk ⟨⟨1,1,0⟩,⟨0,1,0⟩,⟨1,0,1⟩⟩ block515 = true :=
  combine (by decide) block351_ok block514_ok

private def block516 : Plan := .cut 1 1 1 block350 block515
private theorem block516_ok : walk ⟨⟨1,0,1⟩,⟨1,0,0⟩,⟨0,1,0⟩⟩ block516 = true :=
  combine (by decide) block350_ok block515_ok

def atlas : Plan := .cut 2 1 1 block301 block516
theorem atlas_ok : walk Cell.initial atlas = true :=
  combine (by decide) block301_ok block516_ok

#print axioms atlas_ok
end MinPlus38.Cert
