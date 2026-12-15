import HalfOrder.Near.Diag51.Pack0
import HalfOrder.Near.Diag51.Pack1
import HalfOrder.Near.Diag51.Pack2
import HalfOrder.Near.Diag51.Pack3

namespace HalfOrder.Near.Cluster.N51.Diagonal
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

def keys : List (ℤ × ℤ) := Pack0.keys ++ Pack1.keys ++ Pack2.keys ++ Pack3.keys

theorem checked : Rows keys :=
  Rows.append (Rows.append (Rows.append Pack0.checked Pack1.checked) Pack2.checked) Pack3.checked

theorem count : keys.length = 73 := by decide +kernel

#print axioms checked
#print axioms count
end HalfOrder.Near.Cluster.N51.Diagonal
