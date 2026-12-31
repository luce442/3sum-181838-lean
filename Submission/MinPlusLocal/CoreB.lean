import Submission.MinPlusLocal.Samples
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 5000
set_option Elab.async false
namespace MinPlus38.Cert

private theorem check16_0_0 : sample reg16.g reg16.mid.ang reg16.p (reg16.p.mat false false) (-78000000)
    ⟨-36000000, 221190000, [⟨1000000000, 454171000⟩], [⟨1000000000, 436860000⟩]⟩ = true := by decide +kernel

private theorem check16_0_1 : sample reg16.g reg16.mid.ang reg16.p (reg16.p.mat false false) (-36000000)
    ⟨-25500000, 151370000, [⟨1000000000, 451027000⟩], [⟨1000000000, 438046000⟩]⟩ = true := by decide +kernel

private theorem check16_0_2 : sample reg16.g reg16.mid.ang reg16.p (reg16.p.mat false false) (-25500000)
    ⟨-15000000, 107420000, [⟨1000000000, 448537000⟩], [⟨1000000000, 438751000⟩]⟩ = true := by decide +kernel

private theorem check16_0_3 : sample reg16.g reg16.mid.ang reg16.p (reg16.p.mat false false) (-15000000)
    ⟨-9750000, 67870000, [⟨1000000000, 446863000⟩], [⟨1000000000, 440870000⟩]⟩ = true := by decide +kernel

private theorem check16_0_4 : sample reg16.g reg16.mid.ang reg16.p (reg16.p.mat false false) (-9750000)
    ⟨-4500000, 40530000, [⟨1000000000, 445490000⟩], [⟨1000000000, 442108000⟩]⟩ = true := by decide +kernel

private theorem check16_0_5 : sample reg16.g reg16.mid.ang reg16.p (reg16.p.mat false false) (-4500000)
    ⟨750000, 13670000, [⟨1000000000, 444131000⟩], [⟨1000000000, 443336000⟩]⟩ = true := by decide +kernel

private theorem check16_0_6 : sample reg16.g reg16.mid.ang reg16.p (reg16.p.mat false false) 750000
    ⟨6000000, -11720000, [⟨1000000000, 443336000⟩], [⟨1000000000, 444529000⟩]⟩ = true := by decide +kernel

private theorem check16_0_7 : sample reg16.g reg16.mid.ang reg16.p (reg16.p.mat false false) 6000000
    ⟨16500000, -36620000, [⟨1000000000, 442900000⟩], [⟨1000000000, 445712000⟩]⟩ = true := by decide +kernel

private theorem check16_0_8 : sample reg16.g reg16.mid.ang reg16.p (reg16.p.mat false false) 16500000
    ⟨27000000, -73730000, [⟨1000000000, 442667000⟩], [⟨1000000000, 447769000⟩]⟩ = true := by decide +kernel

private theorem check16_0_9 : sample reg16.g reg16.mid.ang reg16.p (reg16.p.mat false false) 27000000
    ⟨48000000, -121090000, [⟨1000000000, 442032000⟩], [⟨1000000000, 450075000⟩]⟩ = true := by decide +kernel

private theorem check16_0_10 : sample reg16.g reg16.mid.ang reg16.p (reg16.p.mat false false) 48000000
    ⟨90000000, -210450000, [⟨1000000000, 440938000⟩], [⟨1000000000, 454560000⟩]⟩ = true := by decide +kernel

private theorem check16_0_pass : reg16.mid.pass reg16.g reg16.p false false = true :=
  slab_ok (by decide +kernel) (add_sample check16_0_0 (
      add_sample check16_0_1 (
      add_sample check16_0_2 (
      add_sample check16_0_3 (
      add_sample check16_0_4 (
      add_sample check16_0_5 (
      add_sample check16_0_6 (
      add_sample check16_0_7 (
      add_sample check16_0_8 (
      add_sample check16_0_9 (
      add_sample check16_0_10 (by decide +kernel))))))))))))

private theorem check16_1_0 : sample reg16.g reg16.left.ang reg16.p (reg16.p.mat true false) (-221733334)
    ⟨-185800000, 819340000, [⟨1000000000, 490182000⟩], [⟨340000000, 430212000⟩, ⟨460000000, 494058000⟩, ⟨1000000000, 526053000⟩]⟩ = true := by decide +kernel

private theorem check16_1_1 : sample reg16.g reg16.left.ang reg16.p (reg16.p.mat true false) (-185800000)
    ⟨-149867000, 648440000, [⟨1000000000, 481559000⟩], [⟨494000000, 437537000⟩, ⟨1000000000, 544543000⟩]⟩ = true := by decide +kernel

private theorem check16_1_2 : sample reg16.g reg16.left.ang reg16.p (reg16.p.mat true false) (-149867000)
    ⟨-113933000, 494630000, [⟨1000000000, 473399000⟩], [⟨1000000000, 441574000⟩]⟩ = true := by decide +kernel

private theorem check16_1_3 : sample reg16.g reg16.left.ang reg16.p (reg16.p.mat true false) (-113933000)
    ⟨-95967000, 410640000, [⟨1000000000, 469158000⟩], [⟨1000000000, 442488000⟩]⟩ = true := by decide +kernel

private theorem check16_1_4 : sample reg16.g reg16.left.ang reg16.p (reg16.p.mat true false) (-95967000)
    ⟨-86983000, 369140000, [⟨1000000000, 467052000⟩], [⟨1000000000, 442714000⟩]⟩ = true := by decide +kernel

private theorem check16_1_5 : sample reg16.g reg16.left.ang reg16.p (reg16.p.mat true false) (-86983000)
    ⟨-82491000, 347660000, [⟨1000000000, 465982000⟩], [⟨1000000000, 442840000⟩]⟩ = true := by decide +kernel

private theorem check16_1_6 : sample reg16.g reg16.left.ang reg16.p (reg16.p.mat true false) (-82491000)
    ⟨-78000000, 331050000, [⟨1000000000, 465025000⟩], [⟨1000000000, 442826000⟩]⟩ = true := by decide +kernel

private theorem check16_1_pass : reg16.left.pass reg16.g reg16.p true false = true :=
  slab_ok (by decide +kernel) (add_sample check16_1_0 (
      add_sample check16_1_1 (
      add_sample check16_1_2 (
      add_sample check16_1_3 (
      add_sample check16_1_4 (
      add_sample check16_1_5 (
      add_sample check16_1_6 (by decide +kernel))))))))

private theorem check16_2_0 : sample reg16.g reg16.right.ang reg16.p (reg16.p.mat false true) 90000000
    ⟨102193000, -303220000, [⟨1000000000, 445802000⟩], [⟨1000000000, 463611000⟩]⟩ = true := by decide +kernel

private theorem check16_2_1 : sample reg16.g reg16.right.ang reg16.p (reg16.p.mat false true) 102193000
    ⟨114386000, -342290000, [⟨1000000000, 445718000⟩], [⟨1000000000, 465759000⟩]⟩ = true := by decide +kernel

private theorem check16_2_2 : sample reg16.g reg16.right.ang reg16.p (reg16.p.mat false true) 114386000
    ⟨138772000, -393070000, [⟨1000000000, 445146000⟩], [⟨1000000000, 468179000⟩]⟩ = true := by decide +kernel

private theorem check16_2_3 : sample reg16.g reg16.right.ang reg16.p (reg16.p.mat false true) 138772000
    ⟨187543000, -488770000, [⟨1000000000, 444123000⟩], [⟨1000000000, 472878000⟩]⟩ = true := by decide +kernel

private theorem check16_2_4 : sample reg16.g reg16.right.ang reg16.p (reg16.p.mat false true) 187543000
    ⟨236314000, -646970000, [⟨494000000, 439183000⟩, ⟨1000000000, 543458000⟩], [⟨1000000000, 481433000⟩]⟩ = true := by decide +kernel

private theorem check16_2_5 : sample reg16.g reg16.right.ang reg16.p (reg16.p.mat false true) 236314000
    ⟨260700000, -793950000, [⟨460000000, 437953000⟩, ⟨1000000000, 528810000⟩], [⟨1000000000, 489643000⟩]⟩ = true := by decide +kernel

private theorem check16_2_6 : sample reg16.g reg16.right.ang reg16.p (reg16.p.mat false true) 260700000
    ⟨285085715, -904790000, [⟨390000000, 429652000⟩, ⟨494000000, 499250000⟩, ⟨1000000000, 527733000⟩], [⟨1000000000, 494728000⟩]⟩ = true := by decide +kernel

private theorem check16_2_pass : reg16.right.pass reg16.g reg16.p false true = true :=
  slab_ok (by decide +kernel) (add_sample check16_2_0 (
      add_sample check16_2_1 (
      add_sample check16_2_2 (
      add_sample check16_2_3 (
      add_sample check16_2_4 (
      add_sample check16_2_5 (
      add_sample check16_2_6 (by decide +kernel))))))))

private theorem check16_3_pass : reg16.both.pass reg16.g reg16.p true true = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

theorem reg16_ok : reg16.pass = true :=
  region_ok (by decide +kernel) (by decide +kernel) check16_0_pass check16_1_pass check16_2_pass check16_3_pass
#print axioms reg16_ok

private theorem check17_0_0 : sample reg17.g reg17.mid.ang reg17.p (reg17.p.mat false false) (-78000000)
    ⟨-36000000, 178710000, [⟨1000000000, 452440000⟩], [⟨1000000000, 440984000⟩]⟩ = true := by decide +kernel

private theorem check17_0_1 : sample reg17.g reg17.mid.ang reg17.p (reg17.p.mat false false) (-36000000)
    ⟨-15000000, 83500000, [⟨1000000000, 447259000⟩], [⟨1000000000, 441800000⟩]⟩ = true := by decide +kernel

private theorem check17_0_2 : sample reg17.g reg17.mid.ang reg17.p (reg17.p.mat false false) (-15000000)
    ⟨-4500000, 33200000, [⟨1000000000, 444607000⟩], [⟨1000000000, 442314000⟩]⟩ = true := by decide +kernel

private theorem check17_0_3 : sample reg17.g reg17.mid.ang reg17.p (reg17.p.mat false false) (-4500000)
    ⟨750000, 6350000, [⟨1000000000, 443241000⟩], [⟨1000000000, 442727000⟩]⟩ = true := by decide +kernel

private theorem check17_0_4 : sample reg17.g reg17.mid.ang reg17.p (reg17.p.mat false false) 750000
    ⟨6000000, -20020000, [⟨1000000000, 441888000⟩], [⟨1000000000, 443675000⟩]⟩ = true := by decide +kernel

private theorem check17_0_5 : sample reg17.g reg17.mid.ang reg17.p (reg17.p.mat false false) 6000000
    ⟨11250000, -47360000, [⟨1000000000, 440514000⟩], [⟨1000000000, 444926000⟩]⟩ = true := by decide +kernel

private theorem check17_0_6 : sample reg17.g reg17.mid.ang reg17.p (reg17.p.mat false false) 11250000
    ⟨16500000, -69820000, [⟨1000000000, 439806000⟩], [⟨1000000000, 446059000⟩]⟩ = true := by decide +kernel

private theorem check17_0_7 : sample reg17.g reg17.mid.ang reg17.p (reg17.p.mat false false) 16500000
    ⟨27000000, -94240000, [⟨1000000000, 439446000⟩], [⟨1000000000, 447240000⟩]⟩ = true := by decide +kernel

private theorem check17_0_8 : sample reg17.g reg17.mid.ang reg17.p (reg17.p.mat false false) 27000000
    ⟨37500000, -129880000, [⟨1000000000, 439237000⟩], [⟨1000000000, 449274000⟩]⟩ = true := by decide +kernel

private theorem check17_0_9 : sample reg17.g reg17.mid.ang reg17.p (reg17.p.mat false false) 37500000
    ⟨48000000, -164550000, [⟨1000000000, 439068000⟩], [⟨1000000000, 451280000⟩]⟩ = true := by decide +kernel

private theorem check17_0_10 : sample reg17.g reg17.mid.ang reg17.p (reg17.p.mat false false) 48000000
    ⟨69000000, -209960000, [⟨1000000000, 438493000⟩], [⟨1000000000, 453556000⟩]⟩ = true := by decide +kernel

private theorem check17_0_11 : sample reg17.g reg17.mid.ang reg17.p (reg17.p.mat false false) 69000000
    ⟨90000000, -274410000, [⟨1000000000, 438357000⟩], [⟨1000000000, 457428000⟩]⟩ = true := by decide +kernel

private theorem check17_0_pass : reg17.mid.pass reg17.g reg17.p false false = true :=
  slab_ok (by decide +kernel) (add_sample check17_0_0 (
      add_sample check17_0_1 (
      add_sample check17_0_2 (
      add_sample check17_0_3 (
      add_sample check17_0_4 (
      add_sample check17_0_5 (
      add_sample check17_0_6 (
      add_sample check17_0_7 (
      add_sample check17_0_8 (
      add_sample check17_0_9 (
      add_sample check17_0_10 (
      add_sample check17_0_11 (by decide +kernel)))))))))))))

private theorem check17_1_0 : sample reg17.g reg17.left.ang reg17.p (reg17.p.mat true false) (-226179876)
    ⟨-152090000, 685550000, [⟨1000000000, 482511000⟩], [⟨110000000, 437161000⟩, ⟨390000000, 434109000⟩, ⟨1000000000, 516682000⟩]⟩ = true := by decide +kernel

private theorem check17_1_1 : sample reg17.g reg17.left.ang reg17.p (reg17.p.mat true false) (-152090000)
    ⟨-115045000, 445310000, [⟨1000000000, 472173000⟩], [⟨1000000000, 447069000⟩]⟩ = true := by decide +kernel

private theorem check17_1_2 : sample reg17.g reg17.left.ang reg17.p (reg17.p.mat true false) (-115045000)
    ⟨-96522000, 363280000, [⟨1000000000, 467949000⟩], [⟨1000000000, 447452000⟩]⟩ = true := by decide +kernel

private theorem check17_1_3 : sample reg17.g reg17.left.ang reg17.p (reg17.p.mat true false) (-96522000)
    ⟨-78000000, 294920000, [⟨1000000000, 464038000⟩], [⟨1000000000, 447396000⟩]⟩ = true := by decide +kernel

private theorem check17_1_pass : reg17.left.pass reg17.g reg17.p true false = true :=
  slab_ok (by decide +kernel) (add_sample check17_1_0 (
      add_sample check17_1_1 (
      add_sample check17_1_2 (
      add_sample check17_1_3 (by decide +kernel)))))

private theorem check17_2_0 : sample reg17.g reg17.right.ang reg17.p (reg17.p.mat false true) 90000000
    ⟨102477000, -326660000, [⟨1000000000, 441584000⟩], [⟨1000000000, 462784000⟩]⟩ = true := by decide +kernel

private theorem check17_2_1 : sample reg17.g reg17.right.ang reg17.p (reg17.p.mat false true) 102477000
    ⟨114953000, -365720000, [⟨1000000000, 441504000⟩], [⟨1000000000, 465002000⟩]⟩ = true := by decide +kernel

private theorem check17_2_2 : sample reg17.g reg17.right.ang reg17.p (reg17.p.mat false true) 114953000
    ⟨139906000, -416500000, [⟨1000000000, 440922000⟩], [⟨1000000000, 467505000⟩]⟩ = true := by decide +kernel

private theorem check17_2_3 : sample reg17.g reg17.right.ang reg17.p (reg17.p.mat false true) 139906000
    ⟨189812000, -521970000, [⟨1000000000, 438424000⟩], [⟨1000000000, 472613000⟩]⟩ = true := by decide +kernel

private theorem check17_2_4 : sample reg17.g reg17.right.ang reg17.p (reg17.p.mat false true) 189812000
    ⟨239718000, -696290000, [⟨460000000, 432322000⟩, ⟨1000000000, 534699000⟩], [⟨1000000000, 481897000⟩]⟩ = true := by decide +kernel

private theorem check17_2_5 : sample reg17.g reg17.right.ang reg17.p (reg17.p.mat false true) 239718000
    ⟨264671000, -831050000, [⟨430000000, 428727000⟩, ⟨1000000000, 522848000⟩], [⟨1000000000, 490079000⟩]⟩ = true := by decide +kernel

private theorem check17_2_6 : sample reg17.g reg17.right.ang reg17.p (reg17.p.mat false true) 264671000
    ⟨289623718, -938480000, [⟨160000000, 424339000⟩, ⟨340000000, 422148000⟩, ⟨430000000, 482505000⟩, ⟨494000000, 506965000⟩, ⟨1000000000, 527241000⟩], [⟨1000000000, 495272000⟩]⟩ = true := by decide +kernel

private theorem check17_2_pass : reg17.right.pass reg17.g reg17.p false true = true :=
  slab_ok (by decide +kernel) (add_sample check17_2_0 (
      add_sample check17_2_1 (
      add_sample check17_2_2 (
      add_sample check17_2_3 (
      add_sample check17_2_4 (
      add_sample check17_2_5 (
      add_sample check17_2_6 (by decide +kernel))))))))

private theorem check17_3_pass : reg17.both.pass reg17.g reg17.p true true = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

theorem reg17_ok : reg17.pass = true :=
  region_ok (by decide +kernel) (by decide +kernel) check17_0_pass check17_1_pass check17_2_pass check17_3_pass
#print axioms reg17_ok

end MinPlus38.Cert
