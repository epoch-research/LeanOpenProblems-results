import Submission.TreeControls
import Submission.BDrop
import Submission.BRec
import Submission.BCorrect

namespace E970.Tree

theorem bank : BankBound := bank_bound (recurrence drop_bound remainder) charge

end E970.Tree
