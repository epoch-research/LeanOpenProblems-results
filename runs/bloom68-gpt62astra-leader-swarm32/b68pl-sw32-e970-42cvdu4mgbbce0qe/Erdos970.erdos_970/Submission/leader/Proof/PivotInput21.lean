import Submission.Proof.BoxReceipt21

/-! # Literal two-dimensional pivot data and its squarefree row identities -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


set_option maxHeartbeats 1000000
noncomputable section
open Finset
open scoped BigOperators Classical
namespace Erdos970.Box21

lemma Dense.level {B R J P α t} (H : Dense B R J P α t) :
    0<t.1 ∧ t.1 ≤ 2^J ∧ P t.1 := by obtain ⟨hc,hp⟩ := mem_filter.mp (mem_product.mp H.index).1; exact ⟨(mem_Icc.mp hc).1,(mem_Icc.mp hc).2,hp⟩

lemma Dense.squarefree {B R J P α t} (H : Dense B R J P α t) (hs : ∀ x∈B, Squarefree x.1 ∧ Squarefree x.2)
    {u} (hu : u∈edges B t) : t.1.Coprime u.1 ∧ t.1.Coprime u.2 ∧ Squarefree t.1 ∧ Squarefree u.1 ∧ Squarefree u.2 := by
  have hh := hs _ (H.true_pair _ hu)
  have h1 : t.1.Coprime u.1 := Nat.coprime_of_squarefree_mul hh.1
  have h2 : t.1.Coprime u.2 := Nat.coprime_of_squarefree_mul hh.2
  exact ⟨h1,h2,((Nat.squarefree_mul h1).1 hh.1).1,((Nat.squarefree_mul h1).1 hh.1).2,((Nat.squarefree_mul h2).1 hh.2).2⟩

/-- Deleting any permitted prime on the first reduced arm produces the
correct parent row stride, including the common gcd in that stride. -/
lemma Dense.parent_row {B R J P α t} (H : Dense B R J P α t) {u} (hu : u∈edges B t) {p : ℕ} (hp : p∣u.1) :
    Nat.lcm (t.1*(u.1/p)) (t.1*u.2) = t.1*(u.1/p)*u.2 ∧
    Nat.lcm (t.1*u.1) (t.1*u.2) = t.1*(u.1/p)*u.2*p := by
  have hr := (H.reduced u hu).of_dvd_left (Nat.div_dvd_of_dvd hp)
  refine ⟨by rw [Nat.lcm_mul_left,hr.lcm_eq_mul,mul_assoc],?_⟩
  calc
    _ = t.1*u.1*u.2 := H.true_lcm _ hu
    _ = t.1*(u.1/p*p)*u.2 := by rw [Nat.div_mul_cancel hp]
    _ = _ := by ring

lemma natural_filter (A : ℕ) (S : Finset ℕ) : (Ico A (2*A)).filter (avoids S) =
    (Ico A (2*A)).filter (fun n => ∀ p∈S, ¬p∣n) := by ext; simp [avoids]

/-- Extract, in literal interval-cardinality form, both full natural
universes and the unduplicated anomalous edge set. The parent equation
is available on *every* edge and *every* deletion, not in expectation. -/
lemma Dense.pivot_data {B R w T S α t} (H : Dense B R (depth w T) (avoids S) α t) (hw : 0<w) :
    ∃ g A D : ℕ, ∃ F : Finset Pair, (0<g ∧ g ≤ (2*w)^T ∧ avoids S g) ∧
      (0<A ∧ 0<D ∧ R < ((2*w)^T*2)*A ∧ R < ((2*w)^T*2)*D) ∧
      (let U := (Ico A (2*A)).filter (fun n => ∀ p∈S, ¬p∣n); let V := (Ico D (2*D)).filter (fun n => ∀ p∈S, ¬p∣n);
        F ⊆ U ×ˢ V ∧ α*U.card*V.card ≤ F.card) ∧
      ∀ x∈F, (g*x.1,g*x.2)∈B ∧ x.1.Coprime x.2 ∧
        ∀ p, p ∣ x.1 → (g*(x.1/p)*x.2)*p = (g*x.1).lcm (g*x.2) := by
  obtain ⟨hg,h1,h2⟩ := H.macro hw
  refine ⟨t.1, 2^t.2.1,2^t.2.2,edges B t, ⟨H.level.1,hg,H.level.2.2⟩,
    ⟨by positivity,by positivity,h1,h2⟩,?_,
    fun x hx => ⟨H.true_pair _ hx,H.reduced _ hx,fun _ h => (H.parent_row hx h).2.symm⟩⟩

  dsimp only; rw [←natural_filter,←natural_filter]; exact ⟨H.natural,H.density.le⟩

end Erdos970.Box21
