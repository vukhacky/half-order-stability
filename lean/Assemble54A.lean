import Assemble53N
import Flat555Closed53
import CU53R.BroadThreeFull53

/-! Prepared session54 aggregate. Acceptance requires all three imports and
the checked whole-chart conclusions; source presence alone proves nothing. -/
namespace HalfOrder.Middle.TransitionRelease.Batch54A
open N51
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def added : Finset (Fin 1143) := Batch53N.added ∪ {555,1049,1054,1059}

theorem fresh : added ⊆ rest := by decide +kernel

theorem closed : ∀ j ∈ added, Closed52 j := by
  intro j hj
  rcases Finset.mem_union.mp hj with old | new
  · exact Batch53N.closed j old
  · simp only [Finset.mem_insert,Finset.mem_singleton] at new
    rcases new with rfl | rfl | rfl | rfl
    · exact Flat555.closed555
    · exact CURBroadThree53.closed1049
    · exact CURBroadThree53.closed1054
    · exact CURBroadThree53.closed1059

theorem added_count : added.card = 154 := by decide +kernel
def pending : Finset (Fin 1143) := rest \ added
theorem pending_count : pending.card = 700 := restricted52_count fresh added_count
theorem solved_count : 1144 - pending.card = 444 := by rw [pending_count]
def Remaining : Prop := Restricted52 pending
theorem reduce : Remaining → Remaining51 := remaining51_of_restricted52 closed
theorem iff_remaining : Remaining ↔ Remaining51 := ⟨reduce,restricted52_of_remaining51⟩
theorem product (h : Remaining) : RemainingProductInterior := product_of_remaining51 (reduce h)

#print axioms fresh
#print axioms closed
#print axioms added_count
#print axioms pending_count
#print axioms solved_count
#print axioms iff_remaining
#print axioms product
end HalfOrder.Middle.TransitionRelease.Batch54A
