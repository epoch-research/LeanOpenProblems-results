import Submission.ExtensionLift

/-! Extension of a forced template by private subdivisions and two new roots. -/
namespace Ex571

namespace Tpl
/-- Keep the old roots, replace every edge by a length-`k` path with private
interior, and add one root per old side adjacent to that side's old free vertices. -/
def extension (T : Tpl) (k : ℕ) (_hk : 1 ≤ k) : Tpl := Extension.template T (k-1)

@[simp] theorem extension_a (T : Tpl) (k : ℕ) (hk : 1 ≤ k) :
    (T.extension k hk).a = T.a + (k-1)*T.b := Extension.template_a _ _
@[simp] theorem extension_b (T : Tpl) (k : ℕ) (hk : 1 ≤ k) :
    (T.extension k hk).b = k*T.b + T.a := by
  rw [extension, Extension.template_b, Nat.sub_add_cancel hk]

/-- At a fixed power, ask `Transfer` for the old forcing constant. Its shadow
then contains the old template power, which lifts to the extension in the host. -/
theorem extension_forces (T : Tpl) (k : ℕ) (hk : 1 ≤ k) {u v : ℝ} (ht : Transfer k u v)
    {t : ℕ} (hpos : 0 < t) (hf : Forces T t u) (hb : 0 < T.b) : Forces (T.extension k hk) t v := by
  cases k with
  | zero => omega
  | succ n =>
    obtain ⟨C,hC,force⟩ := hf
    obtain ⟨D,hD,caps⟩ := ht C hC
    refine ⟨D,hD,?_⟩
    intro V _ G c hp hdense
    obtain ⟨H,hs⟩ := caps G c hp hdense
    apply Extension.lift_seen (H := H) hp hpos hb
    apply force (Extension.Shadow.graph H) Sum.isRight (Extension.Shadow.proper H)
    simpa only [Extension.Shadow.card_edges, Extension.Shadow.card_vertices] using hs
end Tpl

theorem extend_template (T : Tpl) (k : ℕ) (hk : 1 ≤ k) (u v : ℝ) (ht : Transfer k u v)
    (hT : ∀ t : ℕ, 0 < t → Forces T t u) (hb : 0 < T.b) :
    ∃ T' : Tpl, T'.a = T.a+(k-1)*T.b ∧ T'.b = k*T.b+T.a ∧ ∀ t : ℕ, 0 < t → Forces T' t v :=
  ⟨T.extension k hk, T.extension_a k hk, T.extension_b k hk,
    fun t hpos => T.extension_forces k hk ht hpos (hT t hpos) hb⟩

end Ex571
