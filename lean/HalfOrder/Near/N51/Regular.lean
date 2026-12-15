import HalfOrder.Near.N51.Part000
import HalfOrder.Near.N51.Part001
import HalfOrder.Near.N51.Part002
import HalfOrder.Near.N51.Part003
import HalfOrder.Near.N51.Part004
import HalfOrder.Near.N51.Part005
import HalfOrder.Near.N51.Part006
import HalfOrder.Near.N51.Part007
import HalfOrder.Near.N51.Part008
import HalfOrder.Near.N51.Part009
import HalfOrder.Near.N51.Part010
import HalfOrder.Near.N51.Part011
import HalfOrder.Near.N51.Part012
import HalfOrder.Near.N51.Part013
import HalfOrder.Near.N51.Part014
import HalfOrder.Near.N51.Part015
import HalfOrder.Near.N51.Part016
import HalfOrder.Near.N51.Part017
import HalfOrder.Near.N51.Part018
import HalfOrder.Near.N51.Part019
import HalfOrder.Near.N51.Part020
import HalfOrder.Near.N51.Part021
import HalfOrder.Near.N51.Part022
import HalfOrder.Near.N51.Part023
import HalfOrder.Near.N51.Part024
import HalfOrder.Near.N51.Part025
import HalfOrder.Near.N51.Part026
import HalfOrder.Near.N51.Part027
import HalfOrder.Near.N51.Part028
import HalfOrder.Near.N51.Part029

namespace HalfOrder.Near.Cluster.N51.Regular
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def keys : List (ℤ × ℤ) :=
  (((((((((((((((((((((((((((((Part000.keys ++ Part001.keys) ++ Part002.keys) ++ Part003.keys) ++ Part004.keys) ++ Part005.keys) ++ Part006.keys) ++ Part007.keys) ++ Part008.keys) ++ Part009.keys) ++ Part010.keys) ++ Part011.keys) ++ Part012.keys) ++ Part013.keys) ++ Part014.keys) ++ Part015.keys) ++ Part016.keys) ++ Part017.keys) ++ Part018.keys) ++ Part019.keys) ++ Part020.keys) ++ Part021.keys) ++ Part022.keys) ++ Part023.keys) ++ Part024.keys) ++ Part025.keys) ++ Part026.keys) ++ Part027.keys) ++ Part028.keys) ++ Part029.keys)

private theorem checkedRows {l : List (Int × Int)} (h : Checked l) : Rows l := by
  induction h with
  | nil => exact Rows.nil
  | cons p hp _ ih => exact Rows.cons p hp ih

theorem checked : Rows keys :=
  Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Rows.append (Part000.checked) Part001.checked) Part002.checked) Part003.checked) Part004.checked) Part005.checked) Part006.checked) Part007.checked) Part008.checked) Part009.checked) (checkedRows Part010.checked)) (checkedRows Part011.checked)) (checkedRows Part012.checked)) (checkedRows Part013.checked)) (checkedRows Part014.checked)) (checkedRows Part015.checked)) (checkedRows Part016.checked)) (checkedRows Part017.checked)) (checkedRows Part018.checked)) (checkedRows Part019.checked)) (checkedRows Part020.checked)) (checkedRows Part021.checked)) (checkedRows Part022.checked)) (checkedRows Part023.checked)) (checkedRows Part024.checked)) (checkedRows Part025.checked)) (checkedRows Part026.checked)) (checkedRows Part027.checked)) (checkedRows Part028.checked)) (checkedRows Part029.checked)

#print axioms checked
end HalfOrder.Near.Cluster.N51.Regular
