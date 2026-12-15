import Assemble54A
import CUC54.Edge1044Full54
import CUC54.Edge1064Full54

/-! Prepared exact aggregate; no acceptance is asserted before the whole-chart
imports and this module have successful matching Lean receipts. -/
namespace HalfOrder.Middle.TransitionRelease.Batch54B
open N51
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def added : Finset (Fin 1143) := Batch54A.added ∪ {1044,1064}

theorem fresh : added ⊆ rest := by decide +kernel

theorem closed : ∀ j ∈ added, Closed52 j := by
  intro j hj
  rcases Finset.mem_union.mp hj with old | new
  · exact Batch54A.closed j old
  · simp only [Finset.mem_insert,Finset.mem_singleton] at new
    rcases new with rfl | rfl
    · exact MixedEdge1044Cache54.closed1044
    · exact MixedEdge1064Cache54.closed1064

theorem added_count : added.card = 156 := by decide +kernel
def pending : Finset (Fin 1143) := rest \ added
theorem pending_count : pending.card = 698 := restricted52_count fresh added_count
theorem solved_count : 1144 - pending.card = 446 := by rw [pending_count]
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
end HalfOrder.Middle.TransitionRelease.Batch54B
