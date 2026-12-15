import HalfOrder.Contact.FiniteReduction
import HalfOrder.Contact.PointwiseFinite
import HalfOrder.Contact.BlockPositivity

namespace HalfOrder.Contact

/-- Every interior zero in the contact correlation range has a negative derivative. -/
theorem contact_derivative : DerivativeClaim :=
  derivativeClaim_of_pointwise_and_block pointwise_det_finite fun _ hv _ hchi =>
    checked_scaledBlock_pos hv.1 hv.2 hchi.1 hchi.2

/-- The contact range is strict once the middle range supplies its endpoint. -/
theorem contact_strict (middle : MiddleClaim) : ContactClaim :=
  contactClaim_of_derivative middle contact_derivative

end HalfOrder.Contact
