import Submission.MinPlusLocal.Samples
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 5000
set_option Elab.async false
namespace MinPlus38.Cert

private theorem check1_0_0 : sample reg1.g reg1.mid.ang reg1.p (reg1.p.mat false false) (-207601060)
    ⟨-147739000, 681640000, [⟨1000000000, 482801000⟩], [⟨390000000, 426389000⟩, ⟨1000000000, 519273000⟩]⟩ = true := by decide +kernel

private theorem check1_0_1 : sample reg1.g reg1.mid.ang reg1.p (reg1.p.mat false false) (-147739000)
    ⟨-87877000, 454590000, [⟨1000000000, 468949000⟩], [⟨1000000000, 432917000⟩]⟩ = true := by decide +kernel

private theorem check1_0_2 : sample reg1.g reg1.mid.ang reg1.p (reg1.p.mat false false) (-87877000)
    ⟨-57946000, 324220000, [⟨1000000000, 461599000⟩], [⟨1000000000, 434147000⟩]⟩ = true := by decide +kernel

private theorem check1_0_3 : sample reg1.g reg1.mid.ang reg1.p (reg1.p.mat false false) (-57946000)
    ⟨-28015000, 215330000, [⟨1000000000, 454824000⟩], [⟨1000000000, 434084000⟩]⟩ = true := by decide +kernel

private theorem check1_0_4 : sample reg1.g reg1.mid.ang reg1.p (reg1.p.mat false false) (-28015000)
    ⟨-13049000, 101070000, [⟨1000000000, 449945000⟩], [⟨1000000000, 440172000⟩]⟩ = true := by decide +kernel

private theorem check1_0_5 : sample reg1.g reg1.mid.ang reg1.p (reg1.p.mat false false) (-13049000)
    ⟨1916000, 24410000, [⟨1000000000, 446031000⟩], [⟨1000000000, 443671000⟩]⟩ = true := by decide +kernel

private theorem check1_0_6 : sample reg1.g reg1.mid.ang reg1.p (reg1.p.mat false false) 1916000
    ⟨16882000, -52250000, [⟨1000000000, 442131000⟩], [⟨1000000000, 447181000⟩]⟩ = true := by decide +kernel

private theorem check1_0_7 : sample reg1.g reg1.mid.ang reg1.p (reg1.p.mat false false) 16882000
    ⟨31847000, -129880000, [⟨1000000000, 438219000⟩], [⟨1000000000, 450727000⟩]⟩ = true := by decide +kernel

private theorem check1_0_8 : sample reg1.g reg1.mid.ang reg1.p (reg1.p.mat false false) 31847000
    ⟨39330000, -184080000, [⟨1000000000, 435914000⟩], [⟨1000000000, 453695000⟩]⟩ = true := by decide +kernel

private theorem check1_0_9 : sample reg1.g reg1.mid.ang reg1.p (reg1.p.mat false false) 39330000
    ⟨46813000, -223140000, [⟨1000000000, 434152000⟩], [⟨1000000000, 455482000⟩]⟩ = true := by decide +kernel

private theorem check1_0_10 : sample reg1.g reg1.mid.ang reg1.p (reg1.p.mat false false) 46813000
    ⟨61778000, -260250000, [⟨1000000000, 433602000⟩], [⟨1000000000, 457223000⟩]⟩ = true := by decide +kernel

private theorem check1_0_11 : sample reg1.g reg1.mid.ang reg1.p (reg1.p.mat false false) 61778000
    ⟨91709000, -323730000, [⟨1000000000, 432798000⟩], [⟨1000000000, 460434000⟩]⟩ = true := by decide +kernel

private theorem check1_0_12 : sample reg1.g reg1.mid.ang reg1.p (reg1.p.mat false false) 91709000
    ⟨151571000, -439450000, [⟨1000000000, 431497000⟩], [⟨1000000000, 466570000⟩]⟩ = true := by decide +kernel

private theorem check1_0_13 : sample reg1.g reg1.mid.ang reg1.p (reg1.p.mat false false) 151571000
    ⟨211433000, -626460000, [⟨460000000, 427465000⟩, ⟨1000000000, 545982000⟩], [⟨1000000000, 477613000⟩]⟩ = true := by decide +kernel

private theorem check1_0_14 : sample reg1.g reg1.mid.ang reg1.p (reg1.p.mat false false) 211433000
    ⟨271294118, -831540000, [⟨340000000, 418332000⟩, ⟨460000000, 494644000⟩, ⟨1000000000, 527455000⟩], [⟨1000000000, 489155000⟩]⟩ = true := by decide +kernel

private theorem check1_0_pass : reg1.mid.pass reg1.g reg1.p false false = true :=
  slab_ok (by decide +kernel) (add_sample check1_0_0 (
      add_sample check1_0_1 (
      add_sample check1_0_2 (
      add_sample check1_0_3 (
      add_sample check1_0_4 (
      add_sample check1_0_5 (
      add_sample check1_0_6 (
      add_sample check1_0_7 (
      add_sample check1_0_8 (
      add_sample check1_0_9 (
      add_sample check1_0_10 (
      add_sample check1_0_11 (
      add_sample check1_0_12 (
      add_sample check1_0_13 (
      add_sample check1_0_14 (by decide +kernel))))))))))))))))

private theorem check1_1_pass : reg1.left.pass reg1.g reg1.p true false = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

private theorem check1_2_pass : reg1.right.pass reg1.g reg1.p false true = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

private theorem check1_3_pass : reg1.both.pass reg1.g reg1.p true true = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

theorem reg1_ok : reg1.pass = true :=
  region_ok (by decide +kernel) (by decide +kernel) check1_0_pass check1_1_pass check1_2_pass check1_3_pass
#print axioms reg1_ok

private theorem check2_0_0 : sample reg2.g reg2.mid.ang reg2.p (reg2.p.mat false false) (-205544484)
    ⟨-146885000, 691890000, [⟨1000000000, 483218000⟩], [⟨390000000, 427417000⟩, ⟨1000000000, 520150000⟩]⟩ = true := by decide +kernel

private theorem check2_0_1 : sample reg2.g reg2.mid.ang reg2.p (reg2.p.mat false false) (-146885000)
    ⟨-88225000, 479490000, [⟨1000000000, 469826000⟩], [⟨1000000000, 429129000⟩]⟩ = true := by decide +kernel

private theorem check2_0_2 : sample reg2.g reg2.mid.ang reg2.p (reg2.p.mat false false) (-88225000)
    ⟨-58895000, 354000000, [⟨1000000000, 462621000⟩], [⟨1000000000, 430537000⟩]⟩ = true := by decide +kernel

private theorem check2_0_3 : sample reg2.g reg2.mid.ang reg2.p (reg2.p.mat false false) (-58895000)
    ⟨-29565000, 216800000, [⟨1000000000, 455142000⟩], [⟨1000000000, 433804000⟩]⟩ = true := by decide +kernel

private theorem check2_0_4 : sample reg2.g reg2.mid.ang reg2.p (reg2.p.mat false false) (-29565000)
    ⟨-235000, 68360000, [⟨1000000000, 447426000⟩], [⟨1000000000, 440713000⟩]⟩ = true := by decide +kernel

private theorem check2_0_5 : sample reg2.g reg2.mid.ang reg2.p (reg2.p.mat false false) (-235000)
    ⟨29095000, -80570000, [⟨1000000000, 439752000⟩], [⟨1000000000, 447672000⟩]⟩ = true := by decide +kernel

private theorem check2_0_6 : sample reg2.g reg2.mid.ang reg2.p (reg2.p.mat false false) 29095000
    ⟨43760000, -187010000, [⟨1000000000, 435184000⟩], [⟨1000000000, 453584000⟩]⟩ = true := by decide +kernel

private theorem check2_0_7 : sample reg2.g reg2.mid.ang reg2.p (reg2.p.mat false false) 43760000
    ⟨58425000, -261720000, [⟨1000000000, 431382000⟩], [⟨1000000000, 457096000⟩]⟩ = true := by decide +kernel

private theorem check2_0_8 : sample reg2.g reg2.mid.ang reg2.p (reg2.p.mat false false) 58425000
    ⟨87755000, -341800000, [⟨1000000000, 428955000⟩], [⟨1000000000, 460769000⟩]⟩ = true := by decide +kernel

private theorem check2_0_9 : sample reg2.g reg2.mid.ang reg2.p (reg2.p.mat false false) 87755000
    ⟨117085000, -428220000, [⟨1000000000, 429061000⟩], [⟨1000000000, 466148000⟩]⟩ = true := by decide +kernel

private theorem check2_0_10 : sample reg2.g reg2.mid.ang reg2.p (reg2.p.mat false false) 117085000
    ⟨146415000, -508790000, [⟨1000000000, 429370000⟩], [⟨1000000000, 471334000⟩]⟩ = true := by decide +kernel

private theorem check2_0_11 : sample reg2.g reg2.mid.ang reg2.p (reg2.p.mat false false) 146415000
    ⟨205075000, -635740000, [⟨460000000, 424155000⟩, ⟨1000000000, 547048000⟩], [⟨1000000000, 477831000⟩]⟩ = true := by decide +kernel

private theorem check2_0_12 : sample reg2.g reg2.mid.ang reg2.p (reg2.p.mat false false) 205075000
    ⟨263735160, -835940000, [⟨290000000, 415903000⟩, ⟨390000000, 474690000⟩, ⟨530000000, 514275000⟩, ⟨1000000000, 537794000⟩], [⟨1000000000, 489334000⟩]⟩ = true := by decide +kernel

private theorem check2_0_pass : reg2.mid.pass reg2.g reg2.p false false = true :=
  slab_ok (by decide +kernel) (add_sample check2_0_0 (
      add_sample check2_0_1 (
      add_sample check2_0_2 (
      add_sample check2_0_3 (
      add_sample check2_0_4 (
      add_sample check2_0_5 (
      add_sample check2_0_6 (
      add_sample check2_0_7 (
      add_sample check2_0_8 (
      add_sample check2_0_9 (
      add_sample check2_0_10 (
      add_sample check2_0_11 (
      add_sample check2_0_12 (by decide +kernel))))))))))))))

private theorem check2_1_pass : reg2.left.pass reg2.g reg2.p true false = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

private theorem check2_2_pass : reg2.right.pass reg2.g reg2.p false true = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

private theorem check2_3_pass : reg2.both.pass reg2.g reg2.p true true = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

theorem reg2_ok : reg2.pass = true :=
  region_ok (by decide +kernel) (by decide +kernel) check2_0_pass check2_1_pass check2_2_pass check2_3_pass
#print axioms reg2_ok

private theorem check3_0_0 : sample reg3.g reg3.mid.ang reg3.p (reg3.p.mat false false) (-199496454)
    ⟨-142301000, 704590000, [⟨1000000000, 483817000⟩], [⟨390000000, 424023000⟩, ⟨1000000000, 522775000⟩]⟩ = true := by decide +kernel

private theorem check3_0_1 : sample reg3.g reg3.mid.ang reg3.p (reg3.p.mat false false) (-142301000)
    ⟨-85106000, 509280000, [⟨1000000000, 470939000⟩], [⟨1000000000, 423847000⟩]⟩ = true := by decide +kernel

private theorem check3_0_2 : sample reg3.g reg3.mid.ang reg3.p (reg3.p.mat false false) (-85106000)
    ⟨-56508000, 345210000, [⟨1000000000, 462678000⟩], [⟨1000000000, 428160000⟩]⟩ = true := by decide +kernel

private theorem check3_0_3 : sample reg3.g reg3.mid.ang reg3.p (reg3.p.mat false false) (-56508000)
    ⟨-27911000, 202640000, [⟨1000000000, 455098000⟩], [⟨1000000000, 434851000⟩]⟩ = true := by decide +kernel

private theorem check3_0_4 : sample reg3.g reg3.mid.ang reg3.p (reg3.p.mat false false) (-27911000)
    ⟨687000, 60550000, [⟨1000000000, 447591000⟩], [⟨1000000000, 441554000⟩]⟩ = true := by decide +kernel

private theorem check3_0_5 : sample reg3.g reg3.mid.ang reg3.p (reg3.p.mat false false) 687000
    ⟨29284000, -82030000, [⟨1000000000, 440121000⟩], [⟨1000000000, 448303000⟩]⟩ = true := by decide +kernel

private theorem check3_0_6 : sample reg3.g reg3.mid.ang reg3.p (reg3.p.mat false false) 29284000
    ⟨57882000, -226560000, [⟨1000000000, 432644000⟩], [⟨1000000000, 455150000⟩]⟩ = true := by decide +kernel

private theorem check3_0_7 : sample reg3.g reg3.mid.ang reg3.p (reg3.p.mat false false) 57882000
    ⟨72181000, -327150000, [⟨1000000000, 428273000⟩], [⟨1000000000, 460864000⟩]⟩ = true := by decide +kernel

private theorem check3_0_8 : sample reg3.g reg3.mid.ang reg3.p (reg3.p.mat false false) 72181000
    ⟨86479000, -399900000, [⟨1000000000, 424555000⟩], [⟨1000000000, 464335000⟩]⟩ = true := by decide +kernel

private theorem check3_0_9 : sample reg3.g reg3.mid.ang reg3.p (reg3.p.mat false false) 86479000
    ⟨115077000, -467290000, [⟨1000000000, 423192000⟩], [⟨1000000000, 467676000⟩]⟩ = true := by decide +kernel

private theorem check3_0_10 : sample reg3.g reg3.mid.ang reg3.p (reg3.p.mat false false) 115077000
    ⟨143674000, -545410000, [⟨1000000000, 423539000⟩], [⟨1000000000, 472765000⟩]⟩ = true := by decide +kernel

private theorem check3_0_11 : sample reg3.g reg3.mid.ang reg3.p (reg3.p.mat false false) 143674000
    ⟨200869000, -664550000, [⟨430000000, 419135000⟩, ⟨1000000000, 541920000⟩], [⟨1000000000, 479038000⟩]⟩ = true := by decide +kernel

private theorem check3_0_12 : sample reg3.g reg3.mid.ang reg3.p (reg3.p.mat false false) 200869000
    ⟨229467000, -797360000, [⟨390000000, 417407000⟩, ⟨1000000000, 525057000⟩], [⟨1000000000, 488427000⟩]⟩ = true := by decide +kernel

private theorem check3_0_13 : sample reg3.g reg3.mid.ang reg3.p (reg3.p.mat false false) 229467000
    ⟨258064221, -892090000, [⟨290000000, 413110000⟩, ⟨430000000, 484887000⟩, ⟨1000000000, 525481000⟩], [⟨1000000000, 493974000⟩]⟩ = true := by decide +kernel

private theorem check3_0_pass : reg3.mid.pass reg3.g reg3.p false false = true :=
  slab_ok (by decide +kernel) (add_sample check3_0_0 (
      add_sample check3_0_1 (
      add_sample check3_0_2 (
      add_sample check3_0_3 (
      add_sample check3_0_4 (
      add_sample check3_0_5 (
      add_sample check3_0_6 (
      add_sample check3_0_7 (
      add_sample check3_0_8 (
      add_sample check3_0_9 (
      add_sample check3_0_10 (
      add_sample check3_0_11 (
      add_sample check3_0_12 (
      add_sample check3_0_13 (by decide +kernel)))))))))))))))

private theorem check3_1_pass : reg3.left.pass reg3.g reg3.p true false = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

private theorem check3_2_pass : reg3.right.pass reg3.g reg3.p false true = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

private theorem check3_3_pass : reg3.both.pass reg3.g reg3.p true true = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

theorem reg3_ok : reg3.pass = true :=
  region_ok (by decide +kernel) (by decide +kernel) check3_0_pass check3_1_pass check3_2_pass check3_3_pass
#print axioms reg3_ok

end MinPlus38.Cert
