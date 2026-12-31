import Submission.MinPlusLocal.Samples
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 5000
set_option Elab.async false
namespace MinPlus38.Cert

private theorem check0_0_0 : sample reg0.g reg0.mid.ang reg0.p (reg0.p.mat false false) (-208707639)
    ⟨-148107000, 665530000, [⟨1000000000, 482222000⟩], [⟨390000000, 428522000⟩, ⟨1000000000, 518721000⟩]⟩ = true := by decide +kernel

private theorem check0_0_1 : sample reg0.g reg0.mid.ang reg0.p (reg0.p.mat false false) (-148107000)
    ⟨-87507000, 429200000, [⟨1000000000, 468103000⟩], [⟨1000000000, 436619000⟩]⟩ = true := by decide +kernel

private theorem check0_0_2 : sample reg0.g reg0.mid.ang reg0.p (reg0.p.mat false false) (-87507000)
    ⟨-57206000, 297850000, [⟨1000000000, 460725000⟩], [⟨1000000000, 437664000⟩]⟩ = true := by decide +kernel

private theorem check0_0_3 : sample reg0.g reg0.mid.ang reg0.p (reg0.p.mat false false) (-57206000)
    ⟨-26906000, 188960000, [⟨1000000000, 453933000⟩], [⟨1000000000, 437424000⟩]⟩ = true := by decide +kernel

private theorem check0_0_4 : sample reg0.g reg0.mid.ang reg0.p (reg0.p.mat false false) (-26906000)
    ⟨-11756000, 96190000, [⟨1000000000, 449592000⟩], [⟨1000000000, 440414000⟩]⟩ = true := by decide +kernel

private theorem check0_0_5 : sample reg0.g reg0.mid.ang reg0.p (reg0.p.mat false false) (-11756000)
    ⟨3394000, 17580000, [⟨1000000000, 445619000⟩], [⟨1000000000, 443953000⟩]⟩ = true := by decide +kernel

private theorem check0_0_6 : sample reg0.g reg0.mid.ang reg0.p (reg0.p.mat false false) 3394000
    ⟨18544000, -61520000, [⟨1000000000, 441648000⟩], [⟨1000000000, 447514000⟩]⟩ = true := by decide +kernel

private theorem check0_0_7 : sample reg0.g reg0.mid.ang reg0.p (reg0.p.mat false false) 18544000
    ⟨26119000, -118160000, [⟨1000000000, 439272000⟩], [⟨1000000000, 450536000⟩]⟩ = true := by decide +kernel

private theorem check0_0_8 : sample reg0.g reg0.mid.ang reg0.p (reg0.p.mat false false) 26119000
    ⟨33694000, -156740000, [⟨1000000000, 437874000⟩], [⟨1000000000, 452299000⟩]⟩ = true := by decide +kernel

private theorem check0_0_9 : sample reg0.g reg0.mid.ang reg0.p (reg0.p.mat false false) 33694000
    ⟨48845000, -191890000, [⟨1000000000, 437312000⟩], [⟨1000000000, 453980000⟩]⟩ = true := by decide +kernel

private theorem check0_0_10 : sample reg0.g reg0.mid.ang reg0.p (reg0.p.mat false false) 48845000
    ⟨63995000, -241210000, [⟨1000000000, 437146000⟩], [⟨1000000000, 456815000⟩]⟩ = true := by decide +kernel

private theorem check0_0_11 : sample reg0.g reg0.mid.ang reg0.p (reg0.p.mat false false) 63995000
    ⟨94295000, -305180000, [⟨1000000000, 436380000⟩], [⟨1000000000, 460018000⟩]⟩ = true := by decide +kernel

private theorem check0_0_12 : sample reg0.g reg0.mid.ang reg0.p (reg0.p.mat false false) 94295000
    ⟨154895000, -421390000, [⟨1000000000, 435145000⟩], [⟨1000000000, 466129000⟩]⟩ = true := by decide +kernel

private theorem check0_0_13 : sample reg0.g reg0.mid.ang reg0.p (reg0.p.mat false false) 154895000
    ⟨215495000, -612790000, [⟨494000000, 430988000⟩, ⟨1000000000, 555394000⟩], [⟨1000000000, 477225000⟩]⟩ = true := by decide +kernel

private theorem check0_0_14 : sample reg0.g reg0.mid.ang reg0.p (reg0.p.mat false false) 215495000
    ⟨276095239, -824710000, [⟨340000000, 420721000⟩, ⟨460000000, 492779000⟩, ⟨1000000000, 526908000⟩], [⟨1000000000, 488884000⟩]⟩ = true := by decide +kernel

private theorem check0_0_pass : reg0.mid.pass reg0.g reg0.p false false = true :=
  slab_ok (by decide +kernel) (add_sample check0_0_0 (
      add_sample check0_0_1 (
      add_sample check0_0_2 (
      add_sample check0_0_3 (
      add_sample check0_0_4 (
      add_sample check0_0_5 (
      add_sample check0_0_6 (
      add_sample check0_0_7 (
      add_sample check0_0_8 (
      add_sample check0_0_9 (
      add_sample check0_0_10 (
      add_sample check0_0_11 (
      add_sample check0_0_12 (
      add_sample check0_0_13 (
      add_sample check0_0_14 (by decide +kernel))))))))))))))))

private theorem check0_1_pass : reg0.left.pass reg0.g reg0.p true false = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

private theorem check0_2_pass : reg0.right.pass reg0.g reg0.p false true = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

private theorem check0_3_pass : reg0.both.pass reg0.g reg0.p true true = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

theorem reg0_ok : reg0.pass = true :=
  region_ok (by decide +kernel) (by decide +kernel) check0_0_pass check0_1_pass check0_2_pass check0_3_pass
#print axioms reg0_ok

end MinPlus38.Cert
