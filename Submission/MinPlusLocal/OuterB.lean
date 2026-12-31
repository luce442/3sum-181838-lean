import Submission.MinPlusLocal.Samples
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 5000
set_option Elab.async false
namespace MinPlus38.Cert

private theorem check4_0_0 : sample reg4.g reg4.mid.ang reg4.p (reg4.p.mat false false) (-191246637)
    ⟨-137222000, 728030000, [⟨1000000000, 485307000⟩], [⟨390000000, 417978000⟩, ⟨1000000000, 527011000⟩]⟩ = true := by decide +kernel

private theorem check4_0_1 : sample reg4.g reg4.mid.ang reg4.p (reg4.p.mat false false) (-137222000)
    ⟨-83198000, 544920000, [⟨1000000000, 473087000⟩], [⟨1000000000, 418353000⟩]⟩ = true := by decide +kernel

private theorem check4_0_2 : sample reg4.g reg4.mid.ang reg4.p (reg4.p.mat false false) (-83198000)
    ⟨-29173000, 270020000, [⟨1000000000, 458374000⟩], [⟨1000000000, 431264000⟩]⟩ = true := by decide +kernel

private theorem check4_0_3 : sample reg4.g reg4.mid.ang reg4.p (reg4.p.mat false false) (-29173000)
    ⟨24851000, -1950000, [⟨1000000000, 444024000⟩], [⟨1000000000, 444205000⟩]⟩ = true := by decide +kernel

private theorem check4_0_4 : sample reg4.g reg4.mid.ang reg4.p (reg4.p.mat false false) 24851000
    ⟨51864000, -194820000, [⟨1000000000, 435573000⟩], [⟨1000000000, 455215000⟩]⟩ = true := by decide +kernel

private theorem check4_0_5 : sample reg4.g reg4.mid.ang reg4.p (reg4.p.mat false false) 51864000
    ⟨78876000, -330080000, [⟨1000000000, 428580000⟩], [⟨1000000000, 461761000⟩]⟩ = true := by decide +kernel

private theorem check4_0_6 : sample reg4.g reg4.mid.ang reg4.p (reg4.p.mat false false) 78876000
    ⟨105888000, -467770000, [⟨1000000000, 421560000⟩], [⟨1000000000, 468448000⟩]⟩ = true := by decide +kernel

private theorem check4_0_7 : sample reg4.g reg4.mid.ang reg4.p (reg4.p.mat false false) 105888000
    ⟨119394000, -562010000, [⟨1000000000, 418016000⟩], [⟨1000000000, 473940000⟩]⟩ = true := by decide +kernel

private theorem check4_0_8 : sample reg4.g reg4.mid.ang reg4.p (reg4.p.mat false false) 119394000
    ⟨132900000, -601070000, [⟨1000000000, 418158000⟩], [⟨1000000000, 476449000⟩]⟩ = true := by decide +kernel

private theorem check4_0_9 : sample reg4.g reg4.mid.ang reg4.p (reg4.p.mat false false) 132900000
    ⟨159913000, -652830000, [⟨1000000000, 418013000⟩], [⟨1000000000, 479337000⟩]⟩ = true := by decide +kernel

private theorem check4_0_10 : sample reg4.g reg4.mid.ang reg4.p (reg4.p.mat false false) 159913000
    ⟨186925000, -729980000, [⟨430000000, 415630000⟩, ⟨1000000000, 545676000⟩], [⟨1000000000, 484320000⟩]⟩ = true := by decide +kernel

private theorem check4_0_11 : sample reg4.g reg4.mid.ang reg4.p (reg4.p.mat false false) 186925000
    ⟨213937000, -812990000, [⟨340000000, 413440000⟩, ⟨1000000000, 516467000⟩], [⟨1000000000, 489357000⟩]⟩ = true := by decide +kernel

private theorem check4_0_12 : sample reg4.g reg4.mid.ang reg4.p (reg4.p.mat false false) 213937000
    ⟨240949153, -901860000, [⟨290000000, 410147000⟩, ⟨460000000, 494134000⟩, ⟨1000000000, 533248000⟩], [⟨1000000000, 494527000⟩]⟩ = true := by decide +kernel

private theorem check4_0_pass : reg4.mid.pass reg4.g reg4.p false false = true :=
  slab_ok (by decide +kernel) (add_sample check4_0_0 (
      add_sample check4_0_1 (
      add_sample check4_0_2 (
      add_sample check4_0_3 (
      add_sample check4_0_4 (
      add_sample check4_0_5 (
      add_sample check4_0_6 (
      add_sample check4_0_7 (
      add_sample check4_0_8 (
      add_sample check4_0_9 (
      add_sample check4_0_10 (
      add_sample check4_0_11 (
      add_sample check4_0_12 (by decide +kernel))))))))))))))

private theorem check4_1_pass : reg4.left.pass reg4.g reg4.p true false = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

private theorem check4_2_pass : reg4.right.pass reg4.g reg4.p false true = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

private theorem check4_3_pass : reg4.both.pass reg4.g reg4.p true true = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

theorem reg4_ok : reg4.pass = true :=
  region_ok (by decide +kernel) (by decide +kernel) check4_0_pass check4_1_pass check4_2_pass check4_3_pass
#print axioms reg4_ok

private theorem check5_0_0 : sample reg5.g reg5.mid.ang reg5.p (reg5.p.mat false false) (-179009243)
    ⟨-130260000, 746580000, [⟨1000000000, 486380000⟩], [⟨290000000, 409399000⟩, ⟨1000000000, 511062000⟩]⟩ = true := by decide +kernel

private theorem check5_0_1 : sample reg5.g reg5.mid.ang reg5.p (reg5.p.mat false false) (-130260000)
    ⟨-81510000, 498050000, [⟨1000000000, 473151000⟩], [⟨1000000000, 420922000⟩]⟩ = true := by decide +kernel

private theorem check5_0_2 : sample reg5.g reg5.mid.ang reg5.p (reg5.p.mat false false) (-81510000)
    ⟨15990000, 147950000, [⟨1000000000, 450666000⟩], [⟨1000000000, 435390000⟩]⟩ = true := by decide +kernel

private theorem check5_0_3 : sample reg5.g reg5.mid.ang reg5.p (reg5.p.mat false false) 15990000
    ⟨64740000, -199710000, [⟨1000000000, 435116000⟩], [⟨1000000000, 456031000⟩]⟩ = true := by decide +kernel

private theorem check5_0_4 : sample reg5.g reg5.mid.ang reg5.p (reg5.p.mat false false) 64740000
    ⟨113490000, -437500000, [⟨1000000000, 422569000⟩], [⟨1000000000, 468160000⟩]⟩ = true := by decide +kernel

private theorem check5_0_5 : sample reg5.g reg5.mid.ang reg5.p (reg5.p.mat false false) 113490000
    ⟨137865000, -604980000, [⟨1000000000, 416046000⟩], [⟨1000000000, 478254000⟩]⟩ = true := by decide +kernel

private theorem check5_0_6 : sample reg5.g reg5.mid.ang reg5.p (reg5.p.mat false false) 137865000
    ⟨162240000, -731930000, [⟨390000000, 409172000⟩, ⟨1000000000, 542688000⟩], [⟨1000000000, 484478000⟩]⟩ = true := by decide +kernel

private theorem check5_0_7 : sample reg5.g reg5.mid.ang reg5.p (reg5.p.mat false false) 162240000
    ⟨186615000, -822270000, [⟨340000000, 407141000⟩, ⟨1000000000, 523461000⟩], [⟨1000000000, 489660000⟩]⟩ = true := by decide +kernel

private theorem check5_0_8 : sample reg5.g reg5.mid.ang reg5.p (reg5.p.mat false false) 186615000
    ⟨210989107, -893550000, [⟨290000000, 405451000⟩, ⟨1000000000, 509919000⟩], [⟨1000000000, 494263000⟩]⟩ = true := by decide +kernel

private theorem check5_0_pass : reg5.mid.pass reg5.g reg5.p false false = true :=
  slab_ok (by decide +kernel) (add_sample check5_0_0 (
      add_sample check5_0_1 (
      add_sample check5_0_2 (
      add_sample check5_0_3 (
      add_sample check5_0_4 (
      add_sample check5_0_5 (
      add_sample check5_0_6 (
      add_sample check5_0_7 (
      add_sample check5_0_8 (by decide +kernel))))))))))

private theorem check5_1_pass : reg5.left.pass reg5.g reg5.p true false = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

private theorem check5_2_pass : reg5.right.pass reg5.g reg5.p false true = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

private theorem check5_3_pass : reg5.both.pass reg5.g reg5.p true true = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

theorem reg5_ok : reg5.pass = true :=
  region_ok (by decide +kernel) (by decide +kernel) check5_0_pass check5_1_pass check5_2_pass check5_3_pass
#print axioms reg5_ok

private theorem check13_0_0 : sample reg13.g reg13.mid.ang reg13.p (reg13.p.mat false false) (-215672840)
    ⟨-91150000, 477050000, [⟨1000000000, 468592000⟩], [⟨390000000, 433449000⟩, ⟨1000000000, 516639000⟩]⟩ = true := by decide +kernel

private theorem check13_0_1 : sample reg13.g reg13.mid.ang reg13.p (reg13.p.mat false false) (-91150000)
    ⟨-28889000, 176760000, [⟨1000000000, 452290000⟩], [⟨1000000000, 439757000⟩]⟩ = true := by decide +kernel

private theorem check13_0_2 : sample reg13.g reg13.mid.ang reg13.p (reg13.p.mat false false) (-28889000)
    ⟨2241000, 35640000, [⟨1000000000, 444465000⟩], [⟨1000000000, 440935000⟩]⟩ = true := by decide +kernel

private theorem check13_0_3 : sample reg13.g reg13.mid.ang reg13.p (reg13.p.mat false false) 2241000
    ⟨17807000, -65920000, [⟨1000000000, 439805000⟩], [⟨1000000000, 445172000⟩]⟩ = true := by decide +kernel

private theorem check13_0_4 : sample reg13.g reg13.mid.ang reg13.p (reg13.p.mat false false) 17807000
    ⟨33372000, -144040000, [⟨1000000000, 435745000⟩], [⟨1000000000, 448855000⟩]⟩ = true := by decide +kernel

private theorem check13_0_5 : sample reg13.g reg13.mid.ang reg13.p (reg13.p.mat false false) 33372000
    ⟨48937000, -222170000, [⟨1000000000, 431697000⟩], [⟨1000000000, 452554000⟩]⟩ = true := by decide +kernel

private theorem check13_0_6 : sample reg13.g reg13.mid.ang reg13.p (reg13.p.mat false false) 48937000
    ⟨56720000, -276860000, [⟨1000000000, 429315000⟩], [⟨1000000000, 455645000⟩]⟩ = true := by decide +kernel

private theorem check13_0_7 : sample reg13.g reg13.mid.ang reg13.p (reg13.p.mat false false) 56720000
    ⟨64502000, -316410000, [⟨1000000000, 427290000⟩], [⟨1000000000, 457518000⟩]⟩ = true := by decide +kernel

private theorem check13_0_8 : sample reg13.g reg13.mid.ang reg13.p (reg13.p.mat false false) 64502000
    ⟨72285000, -345210000, [⟨1000000000, 426732000⟩], [⟨1000000000, 459103000⟩]⟩ = true := by decide +kernel

private theorem check13_0_9 : sample reg13.g reg13.mid.ang reg13.p (reg13.p.mat false false) 72285000
    ⟨80068000, -369140000, [⟨1000000000, 426678000⟩], [⟨1000000000, 460556000⟩]⟩ = true := by decide +kernel

private theorem check13_0_10 : sample reg13.g reg13.mid.ang reg13.p (reg13.p.mat false false) 80068000
    ⟨95633000, -401370000, [⟨1000000000, 426266000⟩], [⟨1000000000, 462236000⟩]⟩ = true := by decide +kernel

private theorem check13_0_11 : sample reg13.g reg13.mid.ang reg13.p (reg13.p.mat false false) 95633000
    ⟨126764000, -461910000, [⟨1000000000, 425474000⟩], [⟨1000000000, 465492000⟩]⟩ = true := by decide +kernel

private theorem check13_0_12 : sample reg13.g reg13.mid.ang reg13.p (reg13.p.mat false false) 126764000
    ⟨157894000, -545900000, [⟨1000000000, 425622000⟩], [⟨1000000000, 470951000⟩]⟩ = true := by decide +kernel

private theorem check13_0_13 : sample reg13.g reg13.mid.ang reg13.p (reg13.p.mat false false) 157894000
    ⟨189024000, -634770000, [⟨1000000000, 424325000⟩], [⟨1000000000, 476522000⟩]⟩ = true := by decide +kernel

private theorem check13_0_14 : sample reg13.g reg13.mid.ang reg13.p (reg13.p.mat false false) 189024000
    ⟨220155000, -727050000, [⟨460000000, 421629000⟩, ⟨1000000000, 542796000⟩], [⟨1000000000, 482178000⟩]⟩ = true := by decide +kernel

private theorem check13_0_15 : sample reg13.g reg13.mid.ang reg13.p (reg13.p.mat false false) 220155000
    ⟨251286000, -823730000, [⟨390000000, 417802000⟩, ⟨1000000000, 519159000⟩], [⟨1000000000, 487965000⟩]⟩ = true := by decide +kernel

private theorem check13_0_16 : sample reg13.g reg13.mid.ang reg13.p (reg13.p.mat false false) 251286000
    ⟨282416860, -921390000, [⟨340000000, 412622000⟩, ⟨460000000, 492791000⟩, ⟨1000000000, 526332000⟩], [⟨1000000000, 493791000⟩]⟩ = true := by decide +kernel

private theorem check13_0_pass : reg13.mid.pass reg13.g reg13.p false false = true :=
  slab_ok (by decide +kernel) (add_sample check13_0_0 (
      add_sample check13_0_1 (
      add_sample check13_0_2 (
      add_sample check13_0_3 (
      add_sample check13_0_4 (
      add_sample check13_0_5 (
      add_sample check13_0_6 (
      add_sample check13_0_7 (
      add_sample check13_0_8 (
      add_sample check13_0_9 (
      add_sample check13_0_10 (
      add_sample check13_0_11 (
      add_sample check13_0_12 (
      add_sample check13_0_13 (
      add_sample check13_0_14 (
      add_sample check13_0_15 (
      add_sample check13_0_16 (by decide +kernel))))))))))))))))))

private theorem check13_1_pass : reg13.left.pass reg13.g reg13.p true false = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

private theorem check13_2_pass : reg13.right.pass reg13.g reg13.p false true = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

private theorem check13_3_pass : reg13.both.pass reg13.g reg13.p true true = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

theorem reg13_ok : reg13.pass = true :=
  region_ok (by decide +kernel) (by decide +kernel) check13_0_pass check13_1_pass check13_2_pass check13_3_pass
#print axioms reg13_ok

end MinPlus38.Cert
