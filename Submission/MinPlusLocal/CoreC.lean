import Submission.MinPlusLocal.Samples
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 5000
set_option Elab.async false
namespace MinPlus38.Cert

private theorem check18_0_0 : sample reg18.g reg18.mid.ang reg18.p (reg18.p.mat false false) (-78000000)
    ⟨-36000000, 177730000, [⟨1000000000, 452035000⟩], [⟨1000000000, 440034000⟩]⟩ = true := by decide +kernel

private theorem check18_0_1 : sample reg18.g reg18.mid.ang reg18.p (reg18.p.mat false false) (-36000000)
    ⟨-15000000, 83010000, [⟨1000000000, 446826000⟩], [⟨1000000000, 440811000⟩]⟩ = true := by decide +kernel

private theorem check18_0_2 : sample reg18.g reg18.mid.ang reg18.p (reg18.p.mat false false) (-15000000)
    ⟨-4500000, 33690000, [⟨1000000000, 444177000⟩], [⟨1000000000, 441449000⟩]⟩ = true := by decide +kernel

private theorem check18_0_3 : sample reg18.g reg18.mid.ang reg18.p (reg18.p.mat false false) (-4500000)
    ⟨6000000, -12700000, [⟨1000000000, 441605000⟩], [⟨1000000000, 442237000⟩]⟩ = true := by decide +kernel

private theorem check18_0_4 : sample reg18.g reg18.mid.ang reg18.p (reg18.p.mat false false) 6000000
    ⟨16500000, -65430000, [⟨1000000000, 438881000⟩], [⟨1000000000, 444718000⟩]⟩ = true := by decide +kernel

private theorem check18_0_5 : sample reg18.g reg18.mid.ang reg18.p (reg18.p.mat false false) 16500000
    ⟨21750000, -103030000, [⟨1000000000, 437251000⟩], [⟨1000000000, 446822000⟩]⟩ = true := by decide +kernel

private theorem check18_0_6 : sample reg18.g reg18.mid.ang reg18.p (reg18.p.mat false false) 21750000
    ⟨27000000, -129390000, [⟨1000000000, 435894000⟩], [⟨1000000000, 448065000⟩]⟩ = true := by decide +kernel

private theorem check18_0_7 : sample reg18.g reg18.mid.ang reg18.p (reg18.p.mat false false) 27000000
    ⟨32250000, -155760000, [⟨1000000000, 434564000⟩], [⟨1000000000, 449310000⟩]⟩ = true := by decide +kernel

private theorem check18_0_8 : sample reg18.g reg18.mid.ang reg18.p (reg18.p.mat false false) 32250000
    ⟨37500000, -174320000, [⟨1000000000, 434412000⟩], [⟨1000000000, 450355000⟩]⟩ = true := by decide +kernel

private theorem check18_0_9 : sample reg18.g reg18.mid.ang reg18.p (reg18.p.mat false false) 37500000
    ⟨48000000, -198240000, [⟨1000000000, 434094000⟩], [⟨1000000000, 451539000⟩]⟩ = true := by decide +kernel

private theorem check18_0_10 : sample reg18.g reg18.mid.ang reg18.p (reg18.p.mat false false) 48000000
    ⟨69000000, -243650000, [⟨1000000000, 433474000⟩], [⟨1000000000, 453846000⟩]⟩ = true := by decide +kernel

private theorem check18_0_11 : sample reg18.g reg18.mid.ang reg18.p (reg18.p.mat false false) 69000000
    ⟨90000000, -307620000, [⟨1000000000, 433325000⟩], [⟨1000000000, 457749000⟩]⟩ = true := by decide +kernel

private theorem check18_0_pass : reg18.mid.pass reg18.g reg18.p false false = true :=
  slab_ok (by decide +kernel) (add_sample check18_0_0 (
      add_sample check18_0_1 (
      add_sample check18_0_2 (
      add_sample check18_0_3 (
      add_sample check18_0_4 (
      add_sample check18_0_5 (
      add_sample check18_0_6 (
      add_sample check18_0_7 (
      add_sample check18_0_8 (
      add_sample check18_0_9 (
      add_sample check18_0_10 (
      add_sample check18_0_11 (by decide +kernel)))))))))))))

private theorem check18_1_0 : sample reg18.g reg18.left.ang reg18.p (reg18.p.mat true false) (-227005348)
    ⟨-152503000, 657230000, [⟨1000000000, 481802000⟩], [⟨430000000, 436775000⟩, ⟨1000000000, 522779000⟩]⟩ = true := by decide +kernel

private theorem check18_1_1 : sample reg18.g reg18.left.ang reg18.p (reg18.p.mat true false) (-152503000)
    ⟨-115251000, 441410000, [⟨1000000000, 471981000⟩], [⟨1000000000, 446404000⟩]⟩ = true := by decide +kernel

private theorem check18_1_2 : sample reg18.g reg18.left.ang reg18.p (reg18.p.mat true false) (-115251000)
    ⟨-96625000, 359860000, [⟨1000000000, 467734000⟩], [⟨1000000000, 446818000⟩]⟩ = true := by decide +kernel

private theorem check18_1_3 : sample reg18.g reg18.left.ang reg18.p (reg18.p.mat true false) (-96625000)
    ⟨-78000000, 291500000, [⟨1000000000, 463792000⟩], [⟨1000000000, 446772000⟩]⟩ = true := by decide +kernel

private theorem check18_1_pass : reg18.left.pass reg18.g reg18.p true false = true :=
  slab_ok (by decide +kernel) (add_sample check18_1_0 (
      add_sample check18_1_1 (
      add_sample check18_1_2 (
      add_sample check18_1_3 (by decide +kernel)))))

private theorem check18_2_0 : sample reg18.g reg18.right.ang reg18.p (reg18.p.mat false true) 90000000
    ⟨96253000, -354980000, [⟨1000000000, 436122000⟩], [⟨1000000000, 462588000⟩]⟩ = true := by decide +kernel

private theorem check18_2_1 : sample reg18.g reg18.right.ang reg18.p (reg18.p.mat false true) 96253000
    ⟨102506000, -374510000, [⟨1000000000, 436090000⟩], [⟨1000000000, 463721000⟩]⟩ = true := by decide +kernel

private theorem check18_2_2 : sample reg18.g reg18.right.ang reg18.p (reg18.p.mat false true) 102506000
    ⟨115012000, -399900000, [⟨1000000000, 435776000⟩], [⟨1000000000, 465003000⟩]⟩ = true := by decide +kernel

private theorem check18_2_3 : sample reg18.g reg18.right.ang reg18.p (reg18.p.mat false true) 115012000
    ⟨140023000, -449220000, [⟨1000000000, 435185000⟩], [⟨1000000000, 467531000⟩]⟩ = true := by decide +kernel

private theorem check18_2_4 : sample reg18.g reg18.right.ang reg18.p (reg18.p.mat false true) 140023000
    ⟨165035000, -519530000, [⟨1000000000, 435229000⟩], [⟨1000000000, 471838000⟩]⟩ = true := by decide +kernel

private theorem check18_2_5 : sample reg18.g reg18.right.ang reg18.p (reg18.p.mat false true) 165035000
    ⟨190046000, -597170000, [⟨1000000000, 433936000⟩], [⟨1000000000, 476321000⟩]⟩ = true := by decide +kernel

private theorem check18_2_6 : sample reg18.g reg18.right.ang reg18.p (reg18.p.mat false true) 190046000
    ⟨240069000, -724610000, [⟨460000000, 427207000⟩, ⟨1000000000, 535465000⟩], [⟨1000000000, 482172000⟩]⟩ = true := by decide +kernel

private theorem check18_2_7 : sample reg18.g reg18.right.ang reg18.p (reg18.p.mat false true) 240069000
    ⟨265080000, -845700000, [⟨390000000, 423794000⟩, ⟨1000000000, 515480000⟩], [⟨1000000000, 490155000⟩]⟩ = true := by decide +kernel

private theorem check18_2_8 : sample reg18.g reg18.right.ang reg18.p (reg18.p.mat false true) 265080000
    ⟨290091117, -948240000, [⟨110000000, 429178000⟩, ⟨340000000, 417896000⟩, ⟨390000000, 475917000⟩, ⟨460000000, 497653000⟩, ⟨530000000, 517169000⟩, ⟨1000000000, 532082000⟩], [⟨1000000000, 495351000⟩]⟩ = true := by decide +kernel

private theorem check18_2_pass : reg18.right.pass reg18.g reg18.p false true = true :=
  slab_ok (by decide +kernel) (add_sample check18_2_0 (
      add_sample check18_2_1 (
      add_sample check18_2_2 (
      add_sample check18_2_3 (
      add_sample check18_2_4 (
      add_sample check18_2_5 (
      add_sample check18_2_6 (
      add_sample check18_2_7 (
      add_sample check18_2_8 (by decide +kernel))))))))))

private theorem check18_3_pass : reg18.both.pass reg18.g reg18.p true true = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

theorem reg18_ok : reg18.pass = true :=
  region_ok (by decide +kernel) (by decide +kernel) check18_0_pass check18_1_pass check18_2_pass check18_3_pass
#print axioms reg18_ok

private theorem check19_0_0 : sample reg19.g reg19.mid.ang reg19.p (reg19.p.mat false false) (-78000000)
    ⟨-57000000, 298340000, [⟨1000000000, 459170000⟩], [⟨1000000000, 435481000⟩]⟩ = true := by decide +kernel

private theorem check19_0_1 : sample reg19.g reg19.mid.ang reg19.p (reg19.p.mat false false) (-57000000)
    ⟨-36000000, 224120000, [⟨1000000000, 454520000⟩], [⟨1000000000, 435327000⟩]⟩ = true := by decide +kernel

private theorem check19_0_2 : sample reg19.g reg19.mid.ang reg19.p (reg19.p.mat false false) (-36000000)
    ⟨-25500000, 164060000, [⟨1000000000, 451618000⟩], [⟨1000000000, 436655000⟩]⟩ = true := by decide +kernel

private theorem check19_0_3 : sample reg19.g reg19.mid.ang reg19.p (reg19.p.mat false false) (-25500000)
    ⟨-15000000, 109860000, [⟨1000000000, 448872000⟩], [⟨1000000000, 439117000⟩]⟩ = true := by decide +kernel

private theorem check19_0_4 : sample reg19.g reg19.mid.ang reg19.p (reg19.p.mat false false) (-15000000)
    ⟨-4500000, 56150000, [⟨1000000000, 446144000⟩], [⟨1000000000, 441571000⟩]⟩ = true := by decide +kernel

private theorem check19_0_5 : sample reg19.g reg19.mid.ang reg19.p (reg19.p.mat false false) (-4500000)
    ⟨6000000, 1950000, [⟨1000000000, 443411000⟩], [⟨1000000000, 444041000⟩]⟩ = true := by decide +kernel

private theorem check19_0_6 : sample reg19.g reg19.mid.ang reg19.p (reg19.p.mat false false) 6000000
    ⟨27000000, -51270000, [⟨1000000000, 442505000⟩], [⟨1000000000, 446493000⟩]⟩ = true := by decide +kernel

private theorem check19_0_7 : sample reg19.g reg19.mid.ang reg19.p (reg19.p.mat false false) 27000000
    ⟨48000000, -122070000, [⟨1000000000, 442160000⟩], [⟨1000000000, 450526000⟩]⟩ = true := by decide +kernel

private theorem check19_0_8 : sample reg19.g reg19.mid.ang reg19.p (reg19.p.mat false false) 48000000
    ⟨90000000, -210940000, [⟨1000000000, 441138000⟩], [⟨1000000000, 455001000⟩]⟩ = true := by decide +kernel

private theorem check19_0_pass : reg19.mid.pass reg19.g reg19.p false false = true :=
  slab_ok (by decide +kernel) (add_sample check19_0_0 (
      add_sample check19_0_1 (
      add_sample check19_0_2 (
      add_sample check19_0_3 (
      add_sample check19_0_4 (
      add_sample check19_0_5 (
      add_sample check19_0_6 (
      add_sample check19_0_7 (
      add_sample check19_0_8 (by decide +kernel))))))))))

private theorem check19_1_0 : sample reg19.g reg19.left.ang reg19.p (reg19.p.mat true false) (-218666667)
    ⟨-183500000, 828130000, [⟨1000000000, 490367000⟩], [⟨340000000, 428838000⟩, ⟨494000000, 501697000⟩, ⟨1000000000, 531336000⟩]⟩ = true := by decide +kernel

private theorem check19_1_1 : sample reg19.g reg19.left.ang reg19.p (reg19.p.mat true false) (-183500000)
    ⟨-148333000, 663570000, [⟨1000000000, 481943000⟩], [⟨494000000, 437638000⟩, ⟨1000000000, 546583000⟩]⟩ = true := by decide +kernel

private theorem check19_1_2 : sample reg19.g reg19.left.ang reg19.p (reg19.p.mat true false) (-148333000)
    ⟨-113166000, 516600000, [⟨1000000000, 473995000⟩], [⟨1000000000, 439008000⟩]⟩ = true := by decide +kernel

private theorem check19_1_3 : sample reg19.g reg19.left.ang reg19.p (reg19.p.mat true false) (-113166000)
    ⟨-95583000, 434080000, [⟨1000000000, 469810000⟩], [⟨1000000000, 439895000⟩]⟩ = true := by decide +kernel

private theorem check19_1_4 : sample reg19.g reg19.left.ang reg19.p (reg19.p.mat true false) (-95583000)
    ⟨-86791000, 393550000, [⟨1000000000, 467738000⟩], [⟨1000000000, 440100000⟩]⟩ = true := by decide +kernel

private theorem check19_1_5 : sample reg19.g reg19.left.ang reg19.p (reg19.p.mat true false) (-86791000)
    ⟨-82395000, 373540000, [⟨1000000000, 466708000⟩], [⟨1000000000, 440231000⟩]⟩ = true := by decide +kernel

private theorem check19_1_6 : sample reg19.g reg19.left.ang reg19.p (reg19.p.mat true false) (-82395000)
    ⟨-78000000, 356450000, [⟨1000000000, 465747000⟩], [⟨1000000000, 440188000⟩]⟩ = true := by decide +kernel

private theorem check19_1_pass : reg19.left.pass reg19.g reg19.p true false = true :=
  slab_ok (by decide +kernel) (add_sample check19_1_0 (
      add_sample check19_1_1 (
      add_sample check19_1_2 (
      add_sample check19_1_3 (
      add_sample check19_1_4 (
      add_sample check19_1_5 (
      add_sample check19_1_6 (by decide +kernel))))))))

private theorem check19_2_0 : sample reg19.g reg19.right.ang reg19.p (reg19.p.mat false true) 90000000
    ⟨101947000, -303220000, [⟨1000000000, 446166000⟩], [⟨1000000000, 464111000⟩]⟩ = true := by decide +kernel

private theorem check19_2_1 : sample reg19.g reg19.right.ang reg19.p (reg19.p.mat false true) 101947000
    ⟨113893000, -341310000, [⟨1000000000, 446099000⟩], [⟨1000000000, 466208000⟩]⟩ = true := by decide +kernel

private theorem check19_2_2 : sample reg19.g reg19.right.ang reg19.p (reg19.p.mat false true) 113893000
    ⟨137786000, -391110000, [⟨1000000000, 445557000⟩], [⟨1000000000, 468576000⟩]⟩ = true := by decide +kernel

private theorem check19_2_3 : sample reg19.g reg19.right.ang reg19.p (reg19.p.mat false true) 137786000
    ⟨185571000, -485840000, [⟨1000000000, 444602000⟩], [⟨1000000000, 473196000⟩]⟩ = true := by decide +kernel

private theorem check19_2_4 : sample reg19.g reg19.right.ang reg19.p (reg19.p.mat false true) 185571000
    ⟨233357000, -622070000, [⟨494000000, 442076000⟩, ⟨1000000000, 544444000⟩], [⟨1000000000, 481095000⟩]⟩ = true := by decide +kernel

private theorem check19_2_5 : sample reg19.g reg19.right.ang reg19.p (reg19.p.mat false true) 233357000
    ⟨281142858, -836430000, [⟨390000000, 432048000⟩, ⟨530000000, 505424000⟩, ⟨1000000000, 534158000⟩], [⟨1000000000, 490950000⟩]⟩ = true := by decide +kernel

private theorem check19_2_pass : reg19.right.pass reg19.g reg19.p false true = true :=
  slab_ok (by decide +kernel) (add_sample check19_2_0 (
      add_sample check19_2_1 (
      add_sample check19_2_2 (
      add_sample check19_2_3 (
      add_sample check19_2_4 (
      add_sample check19_2_5 (by decide +kernel)))))))

private theorem check19_3_pass : reg19.both.pass reg19.g reg19.p true true = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

theorem reg19_ok : reg19.pass = true :=
  region_ok (by decide +kernel) (by decide +kernel) check19_0_pass check19_1_pass check19_2_pass check19_3_pass
#print axioms reg19_ok

private theorem check20_0_0 : sample reg20.g reg20.mid.ang reg20.p (reg20.p.mat false false) (-78000000)
    ⟨-57000000, 326660000, [⟨1000000000, 460136000⟩], [⟨1000000000, 432571000⟩]⟩ = true := by decide +kernel

private theorem check20_0_1 : sample reg20.g reg20.mid.ang reg20.p (reg20.p.mat false false) (-57000000)
    ⟨-36000000, 247560000, [⟨1000000000, 455341000⟩], [⟨1000000000, 432671000⟩]⟩ = true := by decide +kernel

private theorem check20_0_2 : sample reg20.g reg20.mid.ang reg20.p (reg20.p.mat false false) (-36000000)
    ⟨-15000000, 138670000, [⟨1000000000, 449799000⟩], [⟨1000000000, 437620000⟩]⟩ = true := by decide +kernel

private theorem check20_0_3 : sample reg20.g reg20.mid.ang reg20.p (reg20.p.mat false false) (-15000000)
    ⟨6000000, 30270000, [⟨1000000000, 444299000⟩], [⟨1000000000, 442574000⟩]⟩ = true := by decide +kernel

private theorem check20_0_4 : sample reg20.g reg20.mid.ang reg20.p (reg20.p.mat false false) 6000000
    ⟨27000000, -53710000, [⟨1000000000, 442447000⟩], [⟨1000000000, 446950000⟩]⟩ = true := by decide +kernel

private theorem check20_0_5 : sample reg20.g reg20.mid.ang reg20.p (reg20.p.mat false false) 27000000
    ⟨48000000, -124020000, [⟨1000000000, 442176000⟩], [⟨1000000000, 450979000⟩]⟩ = true := by decide +kernel

private theorem check20_0_6 : sample reg20.g reg20.mid.ang reg20.p (reg20.p.mat false false) 48000000
    ⟨90000000, -211910000, [⟨1000000000, 441257000⟩], [⟨1000000000, 455440000⟩]⟩ = true := by decide +kernel

private theorem check20_0_pass : reg20.mid.pass reg20.g reg20.p false false = true :=
  slab_ok (by decide +kernel) (add_sample check20_0_0 (
      add_sample check20_0_1 (
      add_sample check20_0_2 (
      add_sample check20_0_3 (
      add_sample check20_0_4 (
      add_sample check20_0_5 (
      add_sample check20_0_6 (by decide +kernel))))))))

private theorem check20_1_0 : sample reg20.g reg20.left.ang reg20.p (reg20.p.mat true false) (-215111112)
    ⟨-180834000, 835940000, [⟨1000000000, 490499000⟩], [⟨340000000, 426861000⟩, ⟨494000000, 503476000⟩, ⟨1000000000, 532362000⟩]⟩ = true := by decide +kernel

private theorem check20_1_1 : sample reg20.g reg20.left.ang reg20.p (reg20.p.mat true false) (-180834000)
    ⟨-146556000, 681640000, [⟨1000000000, 482375000⟩], [⟨460000000, 432696000⟩, ⟨1000000000, 539717000⟩]⟩ = true := by decide +kernel

private theorem check20_1_2 : sample reg20.g reg20.left.ang reg20.p (reg20.p.mat true false) (-146556000)
    ⟨-112278000, 542480000, [⟨1000000000, 474665000⟩], [⟨1000000000, 435781000⟩]⟩ = true := by decide +kernel

private theorem check20_1_3 : sample reg20.g reg20.left.ang reg20.p (reg20.p.mat true false) (-112278000)
    ⟨-95139000, 462890000, [⟨1000000000, 470569000⟩], [⟨1000000000, 436686000⟩]⟩ = true := by decide +kernel

private theorem check20_1_4 : sample reg20.g reg20.left.ang reg20.p (reg20.p.mat true false) (-95139000)
    ⟨-86569000, 423830000, [⟨1000000000, 468542000⟩], [⟨1000000000, 436870000⟩]⟩ = true := by decide +kernel

private theorem check20_1_5 : sample reg20.g reg20.left.ang reg20.p (reg20.p.mat true false) (-86569000)
    ⟨-82284000, 403320000, [⟨1000000000, 467506000⟩], [⟨1000000000, 436967000⟩]⟩ = true := by decide +kernel

private theorem check20_1_6 : sample reg20.g reg20.left.ang reg20.p (reg20.p.mat true false) (-82284000)
    ⟨-78000000, 387700000, [⟨1000000000, 466587000⟩], [⟨1000000000, 436924000⟩]⟩ = true := by decide +kernel

private theorem check20_1_pass : reg20.left.pass reg20.g reg20.p true false = true :=
  slab_ok (by decide +kernel) (add_sample check20_1_0 (
      add_sample check20_1_1 (
      add_sample check20_1_2 (
      add_sample check20_1_3 (
      add_sample check20_1_4 (
      add_sample check20_1_5 (
      add_sample check20_1_6 (by decide +kernel))))))))

private theorem check20_2_0 : sample reg20.g reg20.right.ang reg20.p (reg20.p.mat false true) 90000000
    ⟨113321000, -314940000, [⟨1000000000, 445796000⟩], [⟨1000000000, 464801000⟩]⟩ = true := by decide +kernel

private theorem check20_2_1 : sample reg20.g reg20.right.ang reg20.p (reg20.p.mat false true) 113321000
    ⟨136643000, -388180000, [⟨1000000000, 445789000⟩], [⟨1000000000, 468875000⟩]⟩ = true := by decide +kernel

private theorem check20_2_2 : sample reg20.g reg20.right.ang reg20.p (reg20.p.mat false true) 136643000
    ⟨183286000, -479980000, [⟨1000000000, 444914000⟩], [⟨1000000000, 473378000⟩]⟩ = true := by decide +kernel

private theorem check20_2_3 : sample reg20.g reg20.right.ang reg20.p (reg20.p.mat false true) 183286000
    ⟨229929000, -608890000, [⟨530000000, 447073000⟩, ⟨1000000000, 555148000⟩], [⟨1000000000, 481003000⟩]⟩ = true := by decide +kernel

private theorem check20_2_4 : sample reg20.g reg20.right.ang reg20.p (reg20.p.mat false true) 229929000
    ⟨276571429, -802250000, [⟨390000000, 434858000⟩, ⟨530000000, 505080000⟩, ⟨1000000000, 535076000⟩], [⟨1000000000, 490222000⟩]⟩ = true := by decide +kernel

private theorem check20_2_pass : reg20.right.pass reg20.g reg20.p false true = true :=
  slab_ok (by decide +kernel) (add_sample check20_2_0 (
      add_sample check20_2_1 (
      add_sample check20_2_2 (
      add_sample check20_2_3 (
      add_sample check20_2_4 (by decide +kernel))))))

private theorem check20_3_pass : reg20.both.pass reg20.g reg20.p true true = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

theorem reg20_ok : reg20.pass = true :=
  region_ok (by decide +kernel) (by decide +kernel) check20_0_pass check20_1_pass check20_2_pass check20_3_pass
#print axioms reg20_ok

end MinPlus38.Cert
