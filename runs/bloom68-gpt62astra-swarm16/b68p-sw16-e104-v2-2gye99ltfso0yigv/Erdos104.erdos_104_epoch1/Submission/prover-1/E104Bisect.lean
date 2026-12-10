import Submission.E104Borsuk
import Submission.E104Ham

namespace E104Partition

theorem finite_ham_sandwich : Bisector :=
  E104Ham.bisector_of_borsuk E104Borsuk.exists_ne_zero_of_continuous_odd

end E104Partition
