import Submission.Ostmann97.NamedLRAT
import Submission.Ostmann97.CNF97Data
import Submission.Ostmann97.LRAT97Data
set_option maxRecDepth 250000
set_option maxHeartbeats 0
namespace OstmannFinite97Core
named_lrat_proof unsat Ostmann97Data.cnf Ostmann97Data.lrat
#print axioms unsat
end OstmannFinite97Core
