import Submission.TreeControls
import Submission.QBands
import Submission.QLift
import Submission.QReach
import Submission.QRoute

namespace E970.Tree

theorem prime_bands : Bands := bands prime_mass

theorem transport : Route := route guide (reach (lift_band prime_mass))

end E970.Tree
