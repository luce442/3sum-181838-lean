/-
  A linear copy-out routine in the ordinary command language. Register 0
  holds the source pointer. The destination starts immediately after the
  N input words. We reserve 3*N output cells, of which 3*(2*n-1) are used.
-/
import Submission.Boost.CompIR

set_option autoImplicit false
set_option maxHeartbeats 1800000
open Boost Boost.RAM
namespace MinPlusCopy

def body : Cmd :=
  .load 4 0 ;;ₘ .store 1 4 ;;ₘ .bin .plus 0 0 2 ;;ₘ
    .bin .plus 1 1 2 ;;ₘ .bin .plus 3 3 2

def beginCopy : Cmd :=
  .size 1 ;;ₘ .one 2 ;;ₘ .bin .plus 3 1 1 ;;ₘ .bin .plus 3 3 1 ;;ₘ
    .bin .minus 4 1 1 ;;ₘ .bin .minus 3 4 3 ;;ₘ .bin .plus 1 1 2

def send : Cmd := beginCopy ;;ₘ .loop 3 body

variable {L a d j B : ℕ} {s : State} {f : Fin L → ℤ}

structure Cursor {L : ℕ} (a d : ℕ) (f : Fin L → ℤ) (j : ℕ) (s : State) : Prop where
  src : s.reg 0 = ↑(a+j : ℕ)
  dst : s.reg 1 = ↑(d+j : ℕ)
  one : s.reg 2 = 1
  neg : s.reg 3 = (j : ℤ) - L
  srcRoom : a+L ≤ s.hp
  dstRoom : d+L ≤ s.hp
  apart : 0 < L → d+L ≤ a
  srcData : ∀ k : Fin L, s.mem (a+k.val) = f k
  done : ∀ k : Fin L, k.val < j → s.mem (d+k.val) = f k

theorem advance (h : Cursor a d f j s) (hj : j < L) (B : ℕ) :
    ∃ v, Runs B body s v 5 ∧ Cursor a d f (j+1) v := by
  let s1 := s.put 4 (s.mem (a+j))
  let s2 := s1.write (d+j) (s1.reg 4)
  let s3 := s2.put 0 (s2.reg 0 + s2.reg 2)
  let s4 := s3.put 1 (s3.reg 1 + s3.reg 2)
  let s5 := s4.put 3 (s4.reg 3 + s4.reg 2)
  have r1 : Runs B (.load 4 0) s s1 1 :=
    .load _ _ h.src (lt_of_lt_of_le (Nat.add_lt_add_left hj a) h.srcRoom)
  have r2 : Runs B (.store 1 4) s1 s2 1 :=
    .store _ _ h.dst (lt_of_lt_of_le (Nat.add_lt_add_left hj d) h.dstRoom)
  have r3 : Runs B (.bin .plus 0 0 2) s2 s3 1 := .bin .. 
  have r4 : Runs B (.bin .plus 1 1 2) s3 s4 1 := .bin ..
  have r5 : Runs B (.bin .plus 3 3 2) s4 s5 1 := .bin ..
  refine ⟨s5,r1.seq (r2.seq (r3.seq (r4.seq r5))),?_,?_,?_,?_,
    h.srcRoom,h.dstRoom,h.apart,?_,?_⟩
  · simp [s5,s4,s3,s2,s1,State.put,State.write,h.src,h.one]
    omega
  · simp [s5,s4,s3,s2,s1,State.put,State.write,h.dst,h.one]
    omega
  · exact h.one
  · simp [s5,s4,s3,s2,s1,State.put,State.write,h.neg,h.one]
    omega
  · intro k
    have gap := h.apart (by omega)
    change (if a+k.val=d+j then s.mem (a+j) else s.mem (a+k.val)) = _
    rw [if_neg (by omega),h.srcData]
  · intro k hk
    change (if d+k.val=d+j then s.mem (a+j) else s.mem (d+k.val)) = _
    by_cases eq : k.val = j
    · rw [if_pos (by omega),← eq,h.srcData]
    · rw [if_neg (by omega)]
      exact h.done k (by omega)

theorem repeat_copy (room : L ≤ B) (r : ℕ) (hr : j+r=L) (h : Cursor a d f j s) :
    ∃ v, Runs B (.loop 3 body) s v (7*r+2) ∧ ∀ k : Fin L, v.mem (d+k.val) = f k := by
  induction r generalizing j s with
  | zero =>
    have hn := h.neg
    exact ⟨s,.stop _ _ _ (by omega) (by omega),fun k => h.done k (by omega)⟩
  | succ r ih =>
    obtain ⟨v,rv,hv⟩ := advance h (by omega) B
    obtain ⟨z,rz,hz⟩ := ih (j := j+1) (by omega) hv
    have hn := h.neg
    refine ⟨z,?_,hz⟩
    rw [show 7*(r+1)+2=5+2+(7*r+2) by omega]
    exact .more _ (by omega) (by omega) rv rz

variable {N : ℕ}

theorem setup (src : s.reg 0 = a) (length : s.mem 0 = N) (B : ℕ) :
    ∃ v, Runs B beginCopy s v 7 ∧ v.hp=s.hp ∧ v.mem=s.mem ∧ v.reg 0 = a ∧
      v.reg 1 = ↑(N+1 : ℕ) ∧ v.reg 2=1 ∧ v.reg 3 = -↑(3*N : ℕ) := by
  let s1 := s.put 1 (s.mem 0)
  let s2 := s1.put 2 1
  let s3 := s2.put 3 (s2.reg 1+s2.reg 1)
  let s4 := s3.put 3 (s3.reg 3+s3.reg 1)
  let s5 := s4.put 4 (s4.reg 1-s4.reg 1)
  let s6 := s5.put 3 (s5.reg 4-s5.reg 3)
  let s7 := s6.put 1 (s6.reg 1+s6.reg 2)
  have r1 : Runs B (.size 1) s s1 1 := .size ..
  have r2 : Runs B (.one 2) s1 s2 1 := .one ..
  have r3 : Runs B (.bin .plus 3 1 1) s2 s3 1 := .bin ..
  have r4 : Runs B (.bin .plus 3 3 1) s3 s4 1 := .bin ..
  have r5 : Runs B (.bin .minus 4 1 1) s4 s5 1 := .bin ..
  have r6 : Runs B (.bin .minus 3 4 3) s5 s6 1 := .bin ..
  have r7 : Runs B (.bin .plus 1 1 2) s6 s7 1 := .bin ..
  refine ⟨s7,r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq r7))))),rfl,rfl,src,?_,rfl,?_⟩
  · simp [s7,s6,s5,s4,s3,s2,s1,State.put,length]
  · simp [s7,s6,s5,s4,s3,s2,s1,State.put,length]
    omega

theorem send_correct (f : Fin (3*N) → ℤ) (src : s.reg 0 = a) (length : s.mem 0 = N)
    (room : 3*N ≤ B) (srcRoom : a+3*N ≤ s.hp) (dstRoom : N+1+3*N ≤ s.hp)
    (apart : 0 < 3*N → N+1+3*N ≤ a) (data : ∀ j : Fin (3*N), s.mem (a+j.val) = f j) :
    ∃ v, Runs B send s v (21*N+9) ∧ ∀ j : Fin (3*N), v.mem (N+1+j.val) = f j := by
  obtain ⟨v,r,hp,hm,ha,hd,ho,hc⟩ := setup src length B
  have start : Cursor a (N+1) f 0 v := by
    refine ⟨ha,hd,ho,by simpa using hc,?_,?_,apart,?_,?_⟩
    · rw [hp]; exact srcRoom
    · rw [hp]; exact dstRoom
    · rw [hm]; exact data
    · intro k h; omega
  obtain ⟨z,rz,out⟩ := repeat_copy room (3*N) (by omega) start
  refine ⟨z,?_,out⟩
  rw [show 21*N+9 = 7+(7*(3*N)+2) by omega]
  exact r.seq rz

end MinPlusCopy
#print axioms MinPlusCopy.send_correct
