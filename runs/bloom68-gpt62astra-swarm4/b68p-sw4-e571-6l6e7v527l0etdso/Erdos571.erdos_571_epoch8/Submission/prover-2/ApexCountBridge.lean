import Submission.ApexGraph
import Submission.ApexCount

/-! Bridge from the independent ApexCount path extraction to Skel.cone. -/
open SimpleGraph
open Erdos571.ApexCount

namespace Erdos571.Apex

variable {U V : Type} {G : SimpleGraph V} {m : ℕ} {P : Finset (Tuple m V)} {a b : V}

theorem Skel.cone_of_shadow_copy (S : Skel U) (hconn : S.G.Connected)
    (X : Extraction G P a b) (f : S.G.Copy X.graph) : S.cone m ⊑ G := by
  obtain ⟨R,_⟩ := X.exists_routing_of_connected f hconn S.side S.proper
  exact S.cone_le_of R.sites R.apex_adj
    (R.chain_on (S.pos m) S.pos_zero S.pos_last S.pos_mid)

theorem Skel.free_shadow (S : Skel U) (hconn : S.G.Connected) (hfree : (S.cone m).Free G)
    (X : Extraction G P a b) : S.G.Free X.graph := by
  rintro ⟨f⟩
  exact hfree (S.cone_of_shadow_copy hconn X f)

end Erdos571.Apex
