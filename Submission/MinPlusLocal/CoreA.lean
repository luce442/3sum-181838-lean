import Submission.MinPlusLocal.Samples
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 5000
set_option Elab.async false
namespace MinPlus38.Cert

private theorem check14_0_0 : sample reg14.g reg14.mid.ang reg14.p (reg14.p.mat false false) (-78000000)
    ⟨-36000000, 192870000, [⟨1000000000, 452941000⟩], [⟨1000000000, 439578000⟩]⟩ = true := by decide +kernel

private theorem check14_0_1 : sample reg14.g reg14.mid.ang reg14.p (reg14.p.mat false false) (-36000000)
    ⟨-15000000, 96680000, [⟨1000000000, 447730000⟩], [⟨1000000000, 440401000⟩]⟩ = true := by decide +kernel

private theorem check14_0_2 : sample reg14.g reg14.mid.ang reg14.p (reg14.p.mat false false) (-15000000)
    ⟨-4500000, 45900000, [⟨1000000000, 445063000⟩], [⟨1000000000, 440924000⟩]⟩ = true := by decide +kernel

private theorem check14_0_3 : sample reg14.g reg14.mid.ang reg14.p (reg14.p.mat false false) (-4500000)
    ⟨750000, 9280000, [⟨1000000000, 443459000⟩], [⟨1000000000, 442662000⟩]⟩ = true := by decide +kernel

private theorem check14_0_4 : sample reg14.g reg14.mid.ang reg14.p (reg14.p.mat false false) 750000
    ⟨6000000, -15620000, [⟨1000000000, 442667000⟩], [⟨1000000000, 443849000⟩]⟩ = true := by decide +kernel

private theorem check14_0_5 : sample reg14.g reg14.mid.ang reg14.p (reg14.p.mat false false) 6000000
    ⟨16500000, -41020000, [⟨1000000000, 442228000⟩], [⟨1000000000, 445048000⟩]⟩ = true := by decide +kernel

private theorem check14_0_6 : sample reg14.g reg14.mid.ang reg14.p (reg14.p.mat false false) 16500000
    ⟨27000000, -77640000, [⟨1000000000, 441983000⟩], [⟨1000000000, 447101000⟩]⟩ = true := by decide +kernel

private theorem check14_0_7 : sample reg14.g reg14.mid.ang reg14.p (reg14.p.mat false false) 27000000
    ⟨48000000, -125000000, [⟨1000000000, 441339000⟩], [⟨1000000000, 449417000⟩]⟩ = true := by decide +kernel

private theorem check14_0_8 : sample reg14.g reg14.mid.ang reg14.p (reg14.p.mat false false) 48000000
    ⟨90000000, -213870000, [⟨1000000000, 440209000⟩], [⟨1000000000, 453910000⟩]⟩ = true := by decide +kernel

private theorem check14_0_pass : reg14.mid.pass reg14.g reg14.p false false = true :=
  slab_ok (by decide +kernel) (add_sample check14_0_0 (
      add_sample check14_0_1 (
      add_sample check14_0_2 (
      add_sample check14_0_3 (
      add_sample check14_0_4 (
      add_sample check14_0_5 (
      add_sample check14_0_6 (
      add_sample check14_0_7 (
      add_sample check14_0_8 (by decide +kernel))))))))))

private theorem check14_1_0 : sample reg14.g reg14.left.ang reg14.p (reg14.p.mat true false) (-224511546)
    ⟨-187884000, 801760000, [⟨1000000000, 489802000⟩], [⟨390000000, 432706000⟩, ⟨530000000, 511242000⟩, ⟨1000000000, 534419000⟩]⟩ = true := by decide +kernel

private theorem check14_1_1 : sample reg14.g reg14.left.ang reg14.p (reg14.p.mat true false) (-187884000)
    ⟨-151256000, 624020000, [⟨1000000000, 480982000⟩], [⟨494000000, 440560000⟩, ⟨1000000000, 542981000⟩]⟩ = true := by decide +kernel

private theorem check14_1_2 : sample reg14.g reg14.left.ang reg14.p (reg14.p.mat true false) (-151256000)
    ⟨-114628000, 463870000, [⟨1000000000, 472638000⟩], [⟨1000000000, 445260000⟩]⟩ = true := by decide +kernel

private theorem check14_1_3 : sample reg14.g reg14.left.ang reg14.p (reg14.p.mat true false) (-114628000)
    ⟨-96314000, 379390000, [⟨1000000000, 468370000⟩], [⟨1000000000, 445897000⟩]⟩ = true := by decide +kernel

private theorem check14_1_4 : sample reg14.g reg14.left.ang reg14.p (reg14.p.mat true false) (-96314000)
    ⟨-87157000, 337400000, [⟨1000000000, 466244000⟩], [⟨1000000000, 446147000⟩]⟩ = true := by decide +kernel

private theorem check14_1_5 : sample reg14.g reg14.left.ang reg14.p (reg14.p.mat true false) (-87157000)
    ⟨-78000000, 302250000, [⟨1000000000, 464274000⟩], [⟨1000000000, 446120000⟩]⟩ = true := by decide +kernel

private theorem check14_1_pass : reg14.left.pass reg14.g reg14.p true false = true :=
  slab_ok (by decide +kernel) (add_sample check14_1_0 (
      add_sample check14_1_1 (
      add_sample check14_1_2 (
      add_sample check14_1_3 (
      add_sample check14_1_4 (
      add_sample check14_1_5 (by decide +kernel)))))))

private theorem check14_2_0 : sample reg14.g reg14.right.ang reg14.p (reg14.p.mat false true) 90000000
    ⟨102453000, -306150000, [⟨1000000000, 444912000⟩], [⟨1000000000, 462908000⟩]⟩ = true := by decide +kernel

private theorem check14_2_1 : sample reg14.g reg14.right.ang reg14.p (reg14.p.mat false true) 102453000
    ⟨114906000, -346190000, [⟨1000000000, 444824000⟩], [⟨1000000000, 465117000⟩]⟩ = true := by decide +kernel

private theorem check14_2_2 : sample reg14.g reg14.right.ang reg14.p (reg14.p.mat false true) 114906000
    ⟨139811000, -397460000, [⟨1000000000, 444236000⟩], [⟨1000000000, 467592000⟩]⟩ = true := by decide +kernel

private theorem check14_2_3 : sample reg14.g reg14.right.ang reg14.p (reg14.p.mat false true) 139811000
    ⟨189622000, -504880000, [⟨1000000000, 441707000⟩], [⟨1000000000, 472665000⟩]⟩ = true := by decide +kernel

private theorem check14_2_4 : sample reg14.g reg14.right.ang reg14.p (reg14.p.mat false true) 189622000
    ⟨239433000, -679690000, [⟨110000000, 437451000⟩, ⟨460000000, 432975000⟩, ⟨1000000000, 534124000⟩], [⟨1000000000, 481813000⟩]⟩ = true := by decide +kernel

private theorem check14_2_5 : sample reg14.g reg14.right.ang reg14.p (reg14.p.mat false true) 239433000
    ⟨264339000, -823730000, [⟨430000000, 431419000⟩, ⟨1000000000, 522455000⟩], [⟨1000000000, 490116000⟩]⟩ = true := by decide +kernel

private theorem check14_2_6 : sample reg14.g reg14.right.ang reg14.p (reg14.p.mat false true) 264339000
    ⟨289244852, -934080000, [⟨160000000, 428864000⟩, ⟨340000000, 424626000⟩, ⟨430000000, 481518000⟩, ⟨494000000, 506247000⟩, ⟨1000000000, 526891000⟩], [⟨1000000000, 495296000⟩]⟩ = true := by decide +kernel

private theorem check14_2_pass : reg14.right.pass reg14.g reg14.p false true = true :=
  slab_ok (by decide +kernel) (add_sample check14_2_0 (
      add_sample check14_2_1 (
      add_sample check14_2_2 (
      add_sample check14_2_3 (
      add_sample check14_2_4 (
      add_sample check14_2_5 (
      add_sample check14_2_6 (by decide +kernel))))))))

private theorem check14_3_pass : reg14.both.pass reg14.g reg14.p true true = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

theorem reg14_ok : reg14.pass = true :=
  region_ok (by decide +kernel) (by decide +kernel) check14_0_pass check14_1_pass check14_2_pass check14_3_pass
#print axioms reg14_ok

private theorem check15_0_0 : sample reg15.g reg15.mid.ang reg15.p (reg15.p.mat false false) (-78000000)
    ⟨-36000000, 203610000, [⟨1000000000, 453444000⟩], [⟨1000000000, 438595000⟩]⟩ = true := by decide +kernel

private theorem check15_0_1 : sample reg15.g reg15.mid.ang reg15.p (reg15.p.mat false false) (-36000000)
    ⟨-25500000, 135250000, [⟨1000000000, 450338000⟩], [⟨1000000000, 439735000⟩]⟩ = true := by decide +kernel

private theorem check15_0_2 : sample reg15.g reg15.mid.ang reg15.p (reg15.p.mat false false) (-25500000)
    ⟨-15000000, 95700000, [⟨1000000000, 447957000⟩], [⟨1000000000, 439837000⟩]⟩ = true := by decide +kernel

private theorem check15_0_3 : sample reg15.g reg15.mid.ang reg15.p (reg15.p.mat false false) (-15000000)
    ⟨-9750000, 64940000, [⟨1000000000, 446497000⟩], [⟨1000000000, 440526000⟩]⟩ = true := by decide +kernel

private theorem check15_0_4 : sample reg15.g reg15.mid.ang reg15.p (reg15.p.mat false false) (-9750000)
    ⟨-4500000, 38570000, [⟨1000000000, 445146000⟩], [⟨1000000000, 441743000⟩]⟩ = true := by decide +kernel

private theorem check15_0_5 : sample reg15.g reg15.mid.ang reg15.p (reg15.p.mat false false) (-4500000)
    ⟨750000, 11720000, [⟨1000000000, 443786000⟩], [⟨1000000000, 442972000⟩]⟩ = true := by decide +kernel

private theorem check15_0_6 : sample reg15.g reg15.mid.ang reg15.p (reg15.p.mat false false) 750000
    ⟨6000000, -12210000, [⟨1000000000, 443057000⟩], [⟨1000000000, 444132000⟩]⟩ = true := by decide +kernel

private theorem check15_0_7 : sample reg15.g reg15.mid.ang reg15.p (reg15.p.mat false false) 6000000
    ⟨16500000, -37600000, [⟨1000000000, 442687000⟩], [⟨1000000000, 445328000⟩]⟩ = true := by decide +kernel

private theorem check15_0_8 : sample reg15.g reg15.mid.ang reg15.p (reg15.p.mat false false) 16500000
    ⟨27000000, -74220000, [⟨1000000000, 442439000⟩], [⟨1000000000, 447375000⟩]⟩ = true := by decide +kernel

private theorem check15_0_9 : sample reg15.g reg15.mid.ang reg15.p (reg15.p.mat false false) 27000000
    ⟨48000000, -122070000, [⟨1000000000, 441797000⟩], [⟨1000000000, 449697000⟩]⟩ = true := by decide +kernel

private theorem check15_0_10 : sample reg15.g reg15.mid.ang reg15.p (reg15.p.mat false false) 48000000
    ⟨90000000, -211430000, [⟨1000000000, 440672000⟩], [⟨1000000000, 454188000⟩]⟩ = true := by decide +kernel

private theorem check15_0_pass : reg15.mid.pass reg15.g reg15.p false false = true :=
  slab_ok (by decide +kernel) (add_sample check15_0_0 (
      add_sample check15_0_1 (
      add_sample check15_0_2 (
      add_sample check15_0_3 (
      add_sample check15_0_4 (
      add_sample check15_0_5 (
      add_sample check15_0_6 (
      add_sample check15_0_7 (
      add_sample check15_0_8 (
      add_sample check15_0_9 (
      add_sample check15_0_10 (by decide +kernel))))))))))))

private theorem check15_1_0 : sample reg15.g reg15.left.ang reg15.p (reg15.p.mat true false) (-223733334)
    ⟨-187300000, 810550000, [⟨1000000000, 489964000⟩], [⟨390000000, 431545000⟩, ⟨494000000, 506076000⟩, ⟨1000000000, 529882000⟩]⟩ = true := by decide +kernel

private theorem check15_1_1 : sample reg15.g reg15.left.ang reg15.p (reg15.p.mat true false) (-187300000)
    ⟨-150867000, 634770000, [⟨1000000000, 481192000⟩], [⟨494000000, 439186000⟩, ⟨1000000000, 543448000⟩]⟩ = true := by decide +kernel

private theorem check15_1_2 : sample reg15.g reg15.left.ang reg15.p (reg15.p.mat true false) (-150867000)
    ⟨-114433000, 476560000, [⟨1000000000, 472896000⟩], [⟨1000000000, 443697000⟩]⟩ = true := by decide +kernel

private theorem check15_1_3 : sample reg15.g reg15.left.ang reg15.p (reg15.p.mat true false) (-114433000)
    ⟨-96217000, 391600000, [⟨1000000000, 468618000⟩], [⟨1000000000, 444484000⟩]⟩ = true := by decide +kernel

private theorem check15_1_4 : sample reg15.g reg15.left.ang reg15.p (reg15.p.mat true false) (-96217000)
    ⟨-87108000, 349610000, [⟨1000000000, 466493000⟩], [⟨1000000000, 444724000⟩]⟩ = true := by decide +kernel

private theorem check15_1_5 : sample reg15.g reg15.left.ang reg15.p (reg15.p.mat true false) (-87108000)
    ⟨-78000000, 315920000, [⟨1000000000, 464559000⟩], [⟨1000000000, 444699000⟩]⟩ = true := by decide +kernel

private theorem check15_1_pass : reg15.left.pass reg15.g reg15.p true false = true :=
  slab_ok (by decide +kernel) (add_sample check15_1_0 (
      add_sample check15_1_1 (
      add_sample check15_1_2 (
      add_sample check15_1_3 (
      add_sample check15_1_4 (
      add_sample check15_1_5 (by decide +kernel)))))))

private theorem check15_2_0 : sample reg15.g reg15.right.ang reg15.p (reg15.p.mat false true) 90000000
    ⟨102354000, -303710000, [⟨1000000000, 445380000⟩], [⟨1000000000, 463167000⟩]⟩ = true := by decide +kernel

private theorem check15_2_1 : sample reg15.g reg15.right.ang reg15.p (reg15.p.mat false true) 102354000
    ⟨114708000, -343260000, [⟨1000000000, 445289000⟩], [⟨1000000000, 465349000⟩]⟩ = true := by decide +kernel

private theorem check15_2_2 : sample reg15.g reg15.right.ang reg15.p (reg15.p.mat false true) 114708000
    ⟨139415000, -394530000, [⟨1000000000, 444707000⟩], [⟨1000000000, 467806000⟩]⟩ = true := by decide +kernel

private theorem check15_2_3 : sample reg15.g reg15.right.ang reg15.p (reg15.p.mat false true) 139415000
    ⟨188829000, -491210000, [⟨1000000000, 443676000⟩], [⟨1000000000, 472577000⟩]⟩ = true := by decide +kernel

private theorem check15_2_4 : sample reg15.g reg15.right.ang reg15.p (reg15.p.mat false true) 188829000
    ⟨238243000, -662110000, [⟨494000000, 437263000⟩, ⟨1000000000, 543092000⟩], [⟨1000000000, 481545000⟩]⟩ = true := by decide +kernel

private theorem check15_2_5 : sample reg15.g reg15.right.ang reg15.p (reg15.p.mat false true) 238243000
    ⟨262950000, -808590000, [⟨430000000, 433472000⟩, ⟨1000000000, 522593000⟩], [⟨1000000000, 489839000⟩]⟩ = true := by decide +kernel

private theorem check15_2_6 : sample reg15.g reg15.right.ang reg15.p (reg15.p.mat false true) 262950000
    ⟨287657143, -919430000, [⟨390000000, 427828000⟩, ⟨494000000, 499833000⟩, ⟨1000000000, 527286000⟩], [⟨1000000000, 494984000⟩]⟩ = true := by decide +kernel

private theorem check15_2_pass : reg15.right.pass reg15.g reg15.p false true = true :=
  slab_ok (by decide +kernel) (add_sample check15_2_0 (
      add_sample check15_2_1 (
      add_sample check15_2_2 (
      add_sample check15_2_3 (
      add_sample check15_2_4 (
      add_sample check15_2_5 (
      add_sample check15_2_6 (by decide +kernel))))))))

private theorem check15_3_pass : reg15.both.pass reg15.g reg15.p true true = true :=
  slab_ok (by decide +kernel) (by decide +kernel)

theorem reg15_ok : reg15.pass = true :=
  region_ok (by decide +kernel) (by decide +kernel) check15_0_pass check15_1_pass check15_2_pass check15_3_pass
#print axioms reg15_ok

end MinPlus38.Cert
