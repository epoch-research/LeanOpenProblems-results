import Submission.Proof66.Work66.WordPrime
import Submission.Proof66.Work66.TailBudget

/-! A master realizing all prime, slot, scheduling and sign conditions at once. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66

theorem master_exists : Nonempty Master := master_of_words Slot.eventually_word_slots

end E66
