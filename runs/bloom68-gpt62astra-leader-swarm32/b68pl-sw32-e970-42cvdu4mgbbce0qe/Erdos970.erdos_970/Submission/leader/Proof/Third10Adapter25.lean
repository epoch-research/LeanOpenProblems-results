import Submission.Proof.Actual25
import Submission.Proof.GammaMertens10
import Submission.Proof.Root25

set_option autoImplicit true
set_option relaxedAutoImplicit true


/-- Mertens' third theorem supplies the additive prime-price normalization. -/
theorem Actual25.normalization_exp_neg_gamma :
    Actual25.Normalization (Real.exp (-Real.eulerMascheroniConstant)) := by
  obtain ⟨K, hK, h⟩ := Erdos970.Third10.normalized_price
  exact ⟨K, hK, fun _ hn => h hn⟩

#print axioms Actual25.normalization_exp_neg_gamma
