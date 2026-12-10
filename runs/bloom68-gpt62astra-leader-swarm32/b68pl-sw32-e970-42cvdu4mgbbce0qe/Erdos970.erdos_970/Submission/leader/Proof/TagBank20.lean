import Submission.Proof.Free20

/-! Positive model mass on the tagged extension of the critical Selberg support. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Shell20

open Finset
noncomputable section
open scoped Classical

/-- Pairwise disjoint prime shelves indexed by a finite tag pattern. -/
structure Bank (ι : Type*) where
  shelf : ι → Finset ℕ
  prime : ∀ i, ∀ p ∈ shelf i, Nat.Prime p
  disj : ∀ ⦃i j⦄, i ≠ j → Disjoint (shelf i) (shelf j)

namespace Bank
variable {ι : Type*} [Fintype ι] (B : Bank ι)

abbrev Choice := (i : ι) → B.shelf i

def tags := univ.biUnion B.shelf

def prodTag (f : B.Choice) := ∏ i, (f i : ℕ)

def mass := ∏ i, ∑ p∈B.shelf i, (p:ℝ)⁻¹

lemma mem_tags {p : ℕ} {i : ι} (h : p ∈ B.shelf i) : p∈B.tags :=
  mem_biUnion.mpr ⟨i,mem_univ _,h⟩

omit [Fintype ι] in
lemma prime_tag (f : B.Choice) (i : ι) : Nat.Prime (f i : ℕ) := B.prime i _ (f i).property

lemma prodTag_pos (f : B.Choice) : 0 < B.prodTag f := prod_pos (fun i _ ↦ (B.prime_tag f i).pos)

omit [Fintype ι] in
lemma eq_index {p : ℕ} {i j : ι} (hi : p ∈ B.shelf i) (hj : p ∈ B.shelf j) : i=j :=
  by_contra fun h ↦ disjoint_left.mp (B.disj h) hi hj

lemma prodTag_sqfree (f : B.Choice) : Squarefree (B.prodTag f) := by
  apply squarefree_prod_of_pairwise_isCoprime _ (fun i _ ↦ (B.prime_tag f i).squarefree)
  intro i _ j _ hij
  change IsRelPrime (f i : ℕ) (f j : ℕ)
  rw [←Nat.coprime_iff_isRelPrime, Nat.coprime_primes (B.prime_tag f i) (B.prime_tag f j)]
  exact fun e ↦ hij (B.eq_index (e ▸ (f i).property) (f j).property)

lemma prodTag_prime_iff (f : B.Choice) {p : ℕ} (hp : p.Prime) : p ∣ B.prodTag f ↔ ∃ i, p = (f i:ℕ) := by
  simp only [prodTag,hp.prime.dvd_finsetProd_iff,mem_univ,true_and]
  exact exists_congr (fun i ↦ ((B.prime_tag f i).dvd_iff_eq hp.ne_one).trans eq_comm)

lemma tag_dvd (f : B.Choice) (n J : ℕ) (hn : n ∈ cofactors J B.tags) {i : ι} {p : ℕ} (hp : p ∈ B.shelf i) :
    p ∣ B.prodTag f * n ↔ p=(f i:ℕ) := by
  have hpn := (mem_filter.mp hn).2.2 p (B.mem_tags hp)
  rw [(B.prime i p hp).dvd_mul,or_iff_left hpn,B.prodTag_prime_iff _ (B.prime i p hp)]
  constructor
  · rintro ⟨a,rfl⟩; obtain rfl := B.eq_index (f a).property hp; rfl
  · intro h; exact ⟨i,h⟩

lemma recover (f g : B.Choice) {j k J K : ℕ} (hj : j∈cofactors J B.tags)
    (hk : k∈cofactors K B.tags) (he : B.prodTag f*j=B.prodTag g*k) : f = g := by
  funext i
  apply Subtype.ext
  exact (B.tag_dvd g k K hk (f i).property).mp (he ▸ (B.tag_dvd f j J hj (f i).property).mpr rfl)

lemma choice_mass : (∑ f : B.Choice, (B.prodTag f : ℝ)⁻¹) = B.mass := by
  classical
  have := Fintype.prod_sum (fun (i : ι) (q : B.shelf i) ↦ ((q:ℕ):ℝ)⁻¹)
  simpa only [prodTag, Bank.mass, Nat.cast_prod, prod_inv_distrib, sum_coe_sort _ (fun p : ℕ ↦ (p:ℝ)⁻¹)] using this.symm

end Bank

/-- Unmatched part of a squarefree divisor. -/
def offPart (E : Finset ℕ) (d : ℕ) := ∏ p ∈ d.primeFactors ∩ E, p

/-- The extra-support filter: one major tag, small unmatched part and no labels past `R`. -/
def Admit (A E : Finset ℕ) (U R d : ℕ) :=
  Squarefree d ∧ (d.primeFactors ∩ A).card = 1 ∧ offPart E d ≤ U ∧ ∀ p ∈ d.primeFactors, p ≤ R

noncomputable instance (A E : Finset ℕ) (U R : ℕ) : DecidablePred (Admit A E U R) := Classical.decPred _

def dyad (X : ℕ) (A E : Finset ℕ) (U R : ℕ) := (Ioc X (2*X)).filter (Admit A E U R)

namespace Bank
variable {ι : Type*} [Fintype ι] (B : Bank ι)

lemma selected_mem {X U R : ℕ} {E : Finset ℕ} (a : ι) (f : B.Choice)
    (hE : Disjoint B.tags E) (htag : ∀ p∈B.tags, p≤R) (hur : U≤R)
    (hU : 2*(X/B.prodTag f)≤U) {j : ℕ} (hj : j ∈ cofactors (X/B.prodTag f) B.tags) :
    B.prodTag f*j ∈ dyad X (B.shelf a) E U R := by
  let t := B.prodTag f
  have htp : 0<t := B.prodTag_pos _
  obtain ⟨hrange,hsf,hh⟩ := mem_filter.mp hj
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hrange
  have hjp : 0 < j := by omega
  have hdp : t*j≠0 := mul_ne_zero htp.ne' hjp.ne'
  have hcop : t.Coprime j := Nat.Coprime.prod_left fun i _ ↦
    (B.prime_tag f i).coprime_iff_not_dvd.mpr (hh _ (B.mem_tags (f i).property))
  have hparts (p) (hp : p ∈ (t*j).primeFactors) : p∈B.tags ∨ p∣j := by
    obtain ⟨hp,hp'⟩ := Nat.mem_primeFactors_of_ne_zero hdp |>.mp hp
    rcases hp.dvd_mul.mp hp' with h | h
    · obtain ⟨i,rfl⟩ := (B.prodTag_prime_iff _ hp).mp h
      exact Or.inl (B.mem_tags (f i).property)
    · exact Or.inr h
  have hc : (t*j).primeFactors ∩ B.shelf a = {(f a : ℕ)} := by
    ext p; constructor
    · intro h
      obtain ⟨hp',hp⟩ := mem_inter.mp h
      exact mem_singleton.mpr <| (B.tag_dvd f j _ hj hp).mp (Nat.dvd_of_mem_primeFactors hp')
    · intro h; obtain rfl := mem_singleton.mp h
      exact mem_inter.mpr ⟨(B.prime_tag f a).mem_primeFactors ((B.tag_dvd _ _ _ hj (f a).property).mpr rfl) hdp,(f a).property⟩
  have hd : offPart E (t*j) ∣ j := by
    refine (Finset.prod_dvd_prod_of_subset _ _ _ (show (t*j).primeFactors ∩ E ⊆ j.primeFactors from ?_)).trans (Nat.prod_primeFactors_dvd j)
    intro p hp; obtain ⟨hp,he⟩ := mem_inter.mp hp
    exact (Nat.prime_of_mem_primeFactors hp).mem_primeFactors ((hparts p hp).resolve_left fun h ↦ disjoint_left.mp hE h he) hjp.ne'
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,(Nat.squarefree_mul hcop).mpr ⟨B.prodTag_sqfree _,hsf⟩,by simp [hc,t],
    (Nat.le_of_dvd hjp hd).trans (hhi.trans hU),?_⟩
  · simpa only [Nat.mul_comm j t,t] using (Nat.div_lt_iff_lt_mul htp).mp hlo
  · calc
      _ ≤ B.prodTag f * (2*(X/B.prodTag f)) := Nat.mul_le_mul_left _ hhi
      _ = 2*((X/t)*t) := by dsimp [t]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  · intro p hp
    exact (hparts p hp).elim (htag p) (fun h ↦ (Nat.le_of_dvd hjp h).trans (hhi.trans (hU.trans hur)))

/-- A tag bank of mass `M=∏ᵢ Σ_{p∈Bᵢ}1/p` contributes at least `XM/80` distinct
admissible squarefree divisors to **each** dyad `(X,2X]`. -/
theorem tag_count {X U R : ℕ} {E : Finset ℕ} (a : ι) (hE : Disjoint B.tags E)
    (htag : ∀ p∈B.tags, p≤R) (hur : U≤R) (hN : ∀ f, B.prodTag f ≤ X)
    (hU : ∀ f, 2*(X/B.prodTag f)≤U) (hs : ∑ p∈B.tags, (p:ℝ)⁻¹ ≤ 1/200) :
    (X:ℝ)*B.mass/80 ≤ (dyad X (B.shelf a) E U R).card := by
  classical
  let J (f : B.Choice) := X/B.prodTag f
  let S (f : B.Choice) := cofactors (J f) B.tags
  let H (f : B.Choice) := (S f).image (fun j ↦ B.prodTag f*j)
  have hsub : univ.biUnion H ⊆ dyad X (B.shelf a) E U R := by
    intro n hn; obtain ⟨f,_,hf⟩ := mem_biUnion.mp hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
    exact B.selected_mem a f hE htag hur (hU f) hj
  have hdis : ((univ : Finset B.Choice) : Set _).PairwiseDisjoint H := by
    intro f _ g _ hfg
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    obtain ⟨k,hk,e⟩ := mem_image.mp hm
    exact hfg (B.recover _ _ hj hk e.symm)
  have hcar : ∑ f : B.Choice, (S f).card ≤ (dyad X (B.shelf a) E U R).card := by
    have := card_le_card hsub
    rwa [card_biUnion hdis, show (fun f ↦ (H f).card) = fun f ↦ (S f).card from funext fun f ↦
      card_image_of_injective _ (mul_right_injective₀ (B.prodTag_pos f).ne')] at this
  have hc (f : B.Choice) : ((X:ℝ)*(B.prodTag f : ℝ)⁻¹)/80 ≤ (S f).card := by
    have h0 := cofactors_lower (J f) B.tags hs
    have ht := B.prodTag_pos f
    have hj1 : 1≤J f := Nat.div_pos (hN f) ht
    have hj' : X < (J f+1)*B.prodTag f := (Nat.div_lt_iff_lt_mul ht).mp (by change J f<J f+1; omega)
    have h1 : X≤2*J f*B.prodTag f := hj'.le.trans (Nat.mul_le_mul_right _ (by omega))
    have h1r : (X:ℝ)≤2*J f*B.prodTag f := by exact_mod_cast h1
    calc
      _ = (X:ℝ)/(2*B.prodTag f)/40 := by ring
      _ ≤ (J f:ℝ)/40 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      _ ≤ _ := h0
  calc
    _ = ∑ f : B.Choice, ((X:ℝ)*(B.prodTag f : ℝ)⁻¹)/80 := by
      rw [←B.choice_mass, ← sum_div, ← mul_sum]
    _ ≤ ∑ f : B.Choice, ((S f).card:ℝ) := sum_le_sum fun i _ ↦ hc i
    _ ≤ _ := by exact_mod_cast hcar

end Bank
end
end Erdos970.Shell20
