import Submission.Proof.NonstationaryField
import Submission.Proof.RectangleIncidenceClocks

/-! # Finite menus for algebraic tests on actual real coordinates
A sequence of joint parameter/witness tuples has a real specialization of
its entire rational field type. Consequently a countable cover by clopen
field tests already has a finite subcover. This is uniform in the parameters:
they are coordinates in the compactness argument, not named real constants. -/
namespace PacketStrata
noncomputable section
open Set Filter IntermediateField Audit104.Nonstationary
open scoped Classical

inductive Term (v : Type) where
  | var (i : v)
  | rat (r : ℚ)
  | add (a b : Term v)
  | mul (a b : Term v)
  | inv (a : Term v)
  deriving Countable

variable {v b c : Type}

def Term.val {K : Type*} [Field K] [CharZero K] (x : v → K) : Term v → K
  | .var i => x i
  | .rat r => r
  | .add a b => a.val x + b.val x
  | .mul a b => a.val x * b.val x
  | .inv a => (a.val x)⁻¹

theorem Term.natural {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (x : v → K) (e : Term v) : f (e.val x) = e.val (f ∘ x) := by
  induction e <;> simp_all [Term.val]

abbrev Base (x : v → ℝ) := adjoin ℚ (range x)
abbrev Hull (x : v → ℝ) := Audit104.RectangleIncidence.acl ℚ (range x)

theorem Term.mem (x : v → ℝ) (e : Term v) : e.val x ∈ Base x := by
  induction e with
  | var i => exact subset_adjoin _ _ ⟨i,rfl⟩
  | rat r => exact (Base x).algebraMap_mem r
  | add a b ha hb => exact add_mem ha hb
  | mul a b ha hb => exact mul_mem ha hb
  | inv a ha => exact inv_mem ha

theorem Term.rep (x : v → ℝ) (a : Base x) : ∃ e : Term v, e.val x = a := by
  refine IntermediateField.adjoin_induction (F := ℚ) (p := fun z _ ↦ ∃ e : Term v, e.val x = z) ?_ ?_ ?_ ?_ ?_ a.property
  · rintro _ ⟨i,rfl⟩; exact ⟨.var i,rfl⟩
  · intro r; exact ⟨.rat r,rfl⟩
  · rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨.add a b,rfl⟩
  · rintro _ _ ⟨a,rfl⟩; exact ⟨.inv a,rfl⟩
  · rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨.mul a b,rfl⟩

abbrev U := (hyperfilter ℕ).toFilter

def Realizes (s : ℕ → v → ℝ) (x : v → ℝ) := ∀ e f : Term v,
  e.val x = f.val x ↔ ∀ᶠ n in U, e.val (s n) = f.val (s n)

private theorem val_germ (s : ℕ → v → ℝ) (e : Term v) :
    e.val (fun i ↦ seqHom fun n ↦ s n i) = seqHom (fun n ↦ e.val (s n)) := by
  induction e with
  | var i => rfl
  | rat r => exact (map_ratCast (seqHom.comp (Pi.constRingHom ℕ ℝ)) r).symm
  | add a b ha hb => rw [Term.val,ha,hb,← map_add]; rfl
  | mul a b ha hb => rw [Term.val,ha,hb,← map_mul]; rfl
  | inv a ha => rw [Term.val,ha]; rfl

theorem exists_realizes [Finite v] (s : ℕ → v → ℝ) : ∃ x, Realizes s x := by
  let z i := seqHom fun n ↦ s n i
  let F := adjoin ℚ (range z)
  obtain ⟨g⟩ := exists_real_hom_adjoin (finite_range z)
  let a (i : v) : F := ⟨z i,subset_adjoin _ _ ⟨i,rfl⟩⟩
  refine ⟨g ∘ a,fun e f ↦ ?_⟩
  change e.val (g.toRingHom ∘ a) = f.val (g.toRingHom ∘ a) ↔ _
  rw [← e.natural,← f.natural,g.toRingHom.injective.eq_iff,
    ← F.val.toRingHom.injective.eq_iff,e.natural F.val.toRingHom,f.natural F.val.toRingHom]
  change e.val z = f.val z ↔ _
  rw [val_germ,val_germ]; exact Germ.coe_eq

/-- Readable scalar functions and clopen predicates in the field type. -/
def Read (f : (v → ℝ) → ℝ) := ∃ e : Term v, ∀ x, e.val x = f x

def Regular (P : (v → ℝ) → Prop) := ∀ s x, Realizes s x → (P x ↔ ∀ᶠ n in U, P (s n))

namespace Read
variable {f g : (v → ℝ) → ℝ}
theorem var (j : v) : Read (fun x : v → ℝ ↦ x j) := ⟨.var j,fun _ ↦ rfl⟩
theorem rat (q : ℚ) : Read (fun _ : v → ℝ ↦ (q:ℝ)) := ⟨.rat q,fun _ ↦ rfl⟩
theorem zero : Read (fun _ : v → ℝ ↦ (0:ℝ)) := by simpa using (rat (v := v) 0)
theorem one : Read (fun _ : v → ℝ ↦ (1:ℝ)) := by simpa using (rat (v := v) 1)
theorem add (hf : Read f) (hg : Read g) : Read (fun x ↦ f x + g x) := by
  obtain ⟨e,he⟩ := hf; obtain ⟨t,ht⟩ := hg; exact ⟨.add e t,fun x ↦ congrArg₂ (·+·) (he x) (ht x)⟩
theorem mul (hf : Read f) (hg : Read g) : Read (fun x ↦ f x * g x) := by
  obtain ⟨e,he⟩ := hf; obtain ⟨t,ht⟩ := hg; exact ⟨.mul e t,fun x ↦ congrArg₂ (·*·) (he x) (ht x)⟩
theorem inv (hf : Read f) : Read (fun x ↦ (f x)⁻¹) := by
  obtain ⟨e,he⟩ := hf; exact ⟨.inv e,fun x ↦ congrArg _ (he x)⟩
theorem sub (hf : Read f) (hg : Read g) : Read (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add ((rat (-1)).mul hg)
theorem pow (hf : Read f) (m : ℕ) : Read (fun x ↦ f x ^ m) := by
  induction m with
  | zero => simpa using (one (v := v))
  | succ m ih => simpa [pow_succ] using ih.mul hf

theorem sum {ι : Type} [Fintype ι] {f : ι → (v → ℝ) → ℝ} (h : ∀ i, Read (f i)) :
    Read (fun x ↦ ∑ i, f i x) := by
  generalize (Finset.univ : Finset ι) = S
  induction S using Finset.induction_on with
  | empty => simpa using (zero (v := v))
  | insert i S hi ih => simpa [hi] using (h i).add ih

theorem term {u : (v → ℝ) → b → ℝ} (h : ∀ i, Read (fun x ↦ u x i)) (e : Term b) :
    Read (fun x ↦ e.val (u x)) := by
  induction e with
  | var i => exact h i
  | rat r => exact rat r
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb
  | inv a ha => exact ha.inv

theorem eq (hf : Read f) (hg : Read g) : Regular (fun x ↦ f x = g x) := by
  obtain ⟨e,he⟩ := hf; obtain ⟨t,ht⟩ := hg; intro s x H; simpa only [he,ht] using H e t
end Read

namespace Regular
variable {P Q : (v → ℝ) → Prop}
theorem top : Regular (fun _ : v → ℝ ↦ True) := fun _ _ _ ↦ by simp
theorem and (h : Regular P) (k : Regular Q) : Regular (fun x ↦ P x ∧ Q x) := by
  intro s x H; dsimp only; rw [h s x H,k s x H,eventually_and]
theorem not (h : Regular P) : Regular (fun x ↦ ¬ P x) := by
  intro s x H; dsimp only; rw [h s x H]; exact Ultrafilter.eventually_not.symm
theorem all {ι : Type} [Finite ι] {P : ι → (v → ℝ) → Prop} (h : ∀ i, Regular (P i)) :
    Regular (fun x ↦ ∀ i, P i x) := by
  intro s x H; simp only [fun i ↦ h i s x H,eventually_all]
theorem pull {u : (c → ℝ) → v → ℝ} (h : Regular P) (hu : ∀ i, Read (fun x ↦ u x i)) :
    Regular (fun x ↦ P (u x)) := by
  intro s x H; apply h; intro e f; exact (Read.eq (Read.term hu e) (Read.term hu f)) s x H
end Regular

/-- No uniform bound on the degrees of the *a priori* certificates is used.
The result supplies a finite menu before any numerical list is specified. -/
theorem finite_menu [Finite v] {ι : Type} [Countable ι] {P : (v → ℝ) → Prop}
    {Q : ι → (v → ℝ) → Prop} (hP : Regular P) (hQ : ∀ i, Regular (Q i))
    (cover : ∀ x, P x → ∃ i, Q i x) : ∃ S : Finset ι, ∀ x, P x → ∃ i ∈ S, Q i x := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨∅,fun x hx ↦ (cover x hx).elim fun i _ ↦ isEmptyElim i⟩
  | inr _ =>
    obtain ⟨e,he⟩ := exists_surjective_nat ι
    by_contra! hn
    choose s hs hbad using fun n ↦ hn ((Finset.range (n+1)).image e)
    obtain ⟨x,hx⟩ := exists_realizes s
    obtain ⟨i,hi⟩ := cover x ((hP s x hx).mpr (.of_forall hs))
    obtain ⟨m,rfl⟩ := he i
    have hm : ∀ᶠ n in U, m ≤ n := (eventually_ge_atTop m).filter_mono (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    obtain ⟨n,hm,hy⟩ := (hm.and ((hQ _ s x hx).mp hi)).exists
    exact hbad n _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))) hy

end
end PacketStrata
