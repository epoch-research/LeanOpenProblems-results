import Submission.Ostmann97.Seg97C00
import Submission.Ostmann97.Seg97C01
import Submission.Ostmann97.Seg97C02
import Submission.Ostmann97.Seg97C03
import Submission.Ostmann97.Seg97C04
import Submission.Ostmann97.Seg97C05
import Submission.Ostmann97.Seg97C06
import Submission.Ostmann97.Seg97C07
import Submission.Ostmann97.Seg97C08
import Submission.Ostmann97.Seg97C09
import Submission.Ostmann97.Seg97C10
import Submission.Ostmann97.Seg97C11
import Submission.Ostmann97.Seg97C12
import Submission.Ostmann97.Seg97C13
import Submission.Ostmann97.Seg97C14
import Submission.Ostmann97.Seg97C15
import Submission.Ostmann97.Seg97C16
import Submission.Ostmann97.Seg97C17
import Submission.Ostmann97.Seg97C18
import Submission.Ostmann97.Seg97C19
import Submission.Ostmann97.Seg97C20
import Submission.Ostmann97.Seg97C21
import Submission.Ostmann97.Seg97C22
import Submission.Ostmann97.Seg97C23
import Submission.Ostmann97.Seg97C24
import Submission.Ostmann97.Seg97C25
import Submission.Ostmann97.Seg97C26
import Submission.Ostmann97.Seg97C27
import Submission.Ostmann97.Seg97C28
import Submission.Ostmann97.Seg97C29
import Submission.Ostmann97.Seg97C30
import Submission.Ostmann97.Seg97C31
import Submission.Ostmann97.Seg97C32
import Submission.Ostmann97.Seg97C33
import Submission.Ostmann97.Seg97C34
import Submission.Ostmann97.Seg97C35
import Submission.Ostmann97.Seg97C36
import Submission.Ostmann97.Seg97C37
import Submission.Ostmann97.Seg97C38
import Submission.Ostmann97.Seg97C39
import Submission.Ostmann97.Seg97C40

/-! Assemble the independently checked 97-instance subformula chunks. -/
open Ostmann97 Sat
namespace Ostmann97Seg
set_option maxRecDepth 150000
set_option maxHeartbeats 0

def combined : List (List Literal) := C00.input ++ (C01.input ++ (C02.input ++ (C03.input ++ (C04.input ++ (C05.input ++ (C06.input ++ (C07.input ++ (C08.input ++ (C09.input ++ (C10.input ++ (C11.input ++ (C12.input ++ (C13.input ++ (C14.input ++ (C15.input ++ (C16.input ++ (C17.input ++ (C18.input ++ (C19.input ++ (C20.input ++ (C21.input ++ (C22.input ++ (C23.input ++ (C24.input ++ (C25.input ++ (C26.input ++ (C27.input ++ (C28.input ++ (C29.input ++ (C30.input ++ (C31.input ++ (C32.input ++ (C33.input ++ (C34.input ++ (C35.input ++ (C36.input ++ (C37.input ++ (C38.input ++ (C39.input ++ (C40.input))))))))))))))))))))))))))))))))))))))))

theorem combined_valid (v : Valuation) (hv : v.satisfies_fmla finiteCNF) :
    v.satisfies_fmla combined := by
  unfold combined
  exact append_valid v _ _ (C00.valid v hv) (append_valid v _ _ (C01.valid v hv) (append_valid v _ _ (C02.valid v hv) (append_valid v _ _ (C03.valid v hv) (append_valid v _ _ (C04.valid v hv) (append_valid v _ _ (C05.valid v hv) (append_valid v _ _ (C06.valid v hv) (append_valid v _ _ (C07.valid v hv) (append_valid v _ _ (C08.valid v hv) (append_valid v _ _ (C09.valid v hv) (append_valid v _ _ (C10.valid v hv) (append_valid v _ _ (C11.valid v hv) (append_valid v _ _ (C12.valid v hv) (append_valid v _ _ (C13.valid v hv) (append_valid v _ _ (C14.valid v hv) (append_valid v _ _ (C15.valid v hv) (append_valid v _ _ (C16.valid v hv) (append_valid v _ _ (C17.valid v hv) (append_valid v _ _ (C18.valid v hv) (append_valid v _ _ (C19.valid v hv) (append_valid v _ _ (C20.valid v hv) (append_valid v _ _ (C21.valid v hv) (append_valid v _ _ (C22.valid v hv) (append_valid v _ _ (C23.valid v hv) (append_valid v _ _ (C24.valid v hv) (append_valid v _ _ (C25.valid v hv) (append_valid v _ _ (C26.valid v hv) (append_valid v _ _ (C27.valid v hv) (append_valid v _ _ (C28.valid v hv) (append_valid v _ _ (C29.valid v hv) (append_valid v _ _ (C30.valid v hv) (append_valid v _ _ (C31.valid v hv) (append_valid v _ _ (C32.valid v hv) (append_valid v _ _ (C33.valid v hv) (append_valid v _ _ (C34.valid v hv) (append_valid v _ _ (C35.valid v hv) (append_valid v _ _ (C36.valid v hv) (append_valid v _ _ (C37.valid v hv) (append_valid v _ _ (C38.valid v hv) (append_valid v _ _ (C39.valid v hv) (C40.valid v hv))))))))))))))))))))))))))))))))))))))))

#print axioms combined_valid
end Ostmann97Seg
