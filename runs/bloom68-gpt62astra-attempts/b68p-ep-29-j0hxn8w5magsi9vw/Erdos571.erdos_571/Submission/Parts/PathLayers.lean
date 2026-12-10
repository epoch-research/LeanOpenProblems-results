import Submission.Parts.Paths

namespace ET.LinkProof
open Finset
noncomputable section
variable {V : Type} {n : ℕ}

def sn (p : Seq V n) (v : V) : Seq V (n+1) := fun i => if h : i.val ≤ n then p ⟨i,by omega⟩ else v
lemma pt_sn_lo (p : Seq V n) (v : V) {i : ℕ} (hi : i ≤ n) : pt (sn p v) i = pt p i := by
  rw [pt_eq _ (by omega),pt_eq _ hi]; simp [sn,hi]
@[simp] lemma pt_sn_hi (p : Seq V n) (v : V) : pt (sn p v) (n+1) = v := by rw [pt_eq _ (by omega)]; simp [sn]
open Classical in
lemma sn_inj {p : Seq V n} {v : V} (h : Function.Injective p) (hv : v ∉ univ.image p) :
    Function.Injective (sn p v) := by
  intro i l he
  by_cases hi : i.val ≤ n <;> by_cases hl : l.val ≤ n <;> simp [sn,hi,hl] at he
  · exact Fin.ext (congrArg (fun t : Fin (n+1) => t.val) (h he))
  · exact (hv (mem_image.mpr ⟨_,mem_univ _,he⟩)).elim
  · exact (hv (mem_image.mpr ⟨_,mem_univ _,he.symm⟩)).elim
  · exact Fin.ext (by omega)
lemma sn_walk {G : SimpleGraph V} {p : Seq V n} {v : V} (hp : Walks G p) (hv : G.Adj (pt p n) v) : Walks G (sn p v) := by
  intro i hi; by_cases h : i = n
  · simpa [h, pt_sn_lo] using hv
  · rw [pt_sn_lo _ _ (by omega),pt_sn_lo _ _ (by omega)]; exact hp _ (by omega)

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
open Classical in
def simpleSeq (n : ℕ) : Finset (Seq V n) := univ.filter (fun p => Walks G p ∧ Function.Injective p)
lemma simple_count (N q : ℕ) (hd : ∀ v, q+(N+1) ≤ G.degree v) {n : ℕ} (hn : n ≤ N) :
    Fintype.card V * q^n ≤ (simpleSeq G n).card := by
  classical
  induction n with
  | zero =>
    simp only [pow_zero,mul_one,← card_univ]
    exact count_inj (fun (v : V) (_ : Fin (0+1)) => v) (by
      intro v _; apply mem_filter.mpr; exact ⟨mem_univ _, fun i hi => (by omega : False).elim,
        fun i l _ => Fin.ext (by omega)⟩) (fun _ _ _ _ he => congrFun he 0)
  | succ n ih =>
    let P := simpleSeq G n
    let free (p : Seq V n) := G.neighborFinset (pt p n) \ univ.image p
    have hf (p : Seq V n) : q ≤ (free p).card := by
      have h := le_card_sdiff (univ.image p) (G.neighborFinset (pt p n))
      rw [G.card_neighborFinset_eq_degree] at h
      have h' : (univ.image p).card ≤ n+1 := by simpa only [card_univ,Fintype.card_fin] using (card_image_le (f := p) (s := univ))
      exact le_trans (by have := hd (pt p n); omega) h
    let e (p : Seq V n) : Fin q ↪ free p := (Function.Embedding.nonempty_of_card_le (by simpa using hf p)).some
    let f (z : Seq V n × Fin q) := sn z.1 (e z.1 z.2).val
    have hc : (P ×ˢ (univ : Finset (Fin q))).card ≤ (simpleSeq G (n+1)).card := by
      apply count_inj f
      · rintro ⟨p,i⟩ hi; have hp := (mem_filter.mp (mem_product.mp hi).1).2
        obtain ⟨hadj,havoid⟩ := mem_sdiff.mp (e p i).property
        exact mem_filter.mpr ⟨mem_univ _,sn_walk hp.1 ((G.mem_neighborFinset _ _).mp hadj), sn_inj hp.2 havoid⟩
      · rintro ⟨p,i⟩ _ ⟨r,l⟩ _ he
        have he' : p = r := by apply seq_ext; intro t ht; simpa [f,pt_sn_lo _ _ ht] using congrArg (pt · t) he
        subst r; have := congrArg (pt · (n+1)) he
        simp only [f,pt_sn_hi] at this
        exact Prod.ext rfl ((e p).injective (Subtype.ext this))
    simpa [P,pow_succ,mul_assoc] using (Nat.mul_le_mul_right q (ih (by omega))).trans (by simpa using hc)

/-- Some positional coloring captures a constant fraction of any family of simple paths.
Repair an arbitrary coloring on the path, retaining its old values as auxiliary data. -/
lemma layer_family (P : Finset (Seq V n)) (hp : ∀ p ∈ P, Function.Injective p) :
    ∃ (tag : V → Fin (n+1)) (T : Finset (Seq V n)), T ⊆ P ∧
      (∀ p ∈ T, ∀ i, tag (p i) = i) ∧ P.card ≤ (n+1)^(n+1) * T.card := by
  classical
  let C := V → Fin (n+1)
  let good (c : C) := P.filter (fun p => ∀ i, c (p i) = i)
  let repair (p : Seq V n) (c : C) (v : V) := if ∃ i, p i = v then Function.invFun p v else c v
  let U := (univ : Finset C).sigma (fun c => good c)
  let enc (z : Seq V n × C) := ((⟨repair z.1 z.2,z.1⟩ : Sigma fun _ : C => Seq V n), z.2 ∘ z.1)
  have hb : (P ×ˢ (univ : Finset C)).card ≤ (U ×ˢ (univ : Finset (Fin (n+1) → Fin (n+1)))).card := by
    apply count_inj enc
    · rintro ⟨p,c⟩ h; have hm := (mem_product.mp h).1
      refine mem_product.mpr ⟨mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr ⟨hm,?_⟩⟩,mem_univ _⟩
      intro i; change repair p c (p i) = i; simp [repair,show ∃ j, p j = p i from ⟨i,rfl⟩, Function.leftInverse_invFun (hp _ hm) i]
    · rintro ⟨p,c⟩ _ ⟨q,b⟩ _ h
      have ep := congrArg (fun z => z.1.2) h; change p = q at ep; subst q
      refine Prod.ext rfl ?_; change c = b; funext v
      by_cases hv : ∃ i, p i = v
      · obtain ⟨i,rfl⟩ := hv; exact congrFun (congrArg Prod.snd h) i
      · simpa [enc,repair,hv] using congrFun (congrArg (fun z => z.1.1) h) v
  obtain ⟨c,_,hm⟩ := (univ : Finset C).exists_max_image (fun c => (good c).card) univ_nonempty
  have hu : U.card ≤ Fintype.card C * (good c).card := by
    dsimp [U]; rw [card_sigma]; exact (sum_le_sum hm).trans_eq (by simp)
  refine ⟨c,good c,filter_subset _ _,fun p h => (mem_filter.mp h).2,?_⟩
  apply Nat.le_of_mul_le_mul_right (c := Fintype.card C) _ Fintype.card_pos
  simp only [card_product,card_univ,Fintype.card_fun,Fintype.card_fin] at hb
  calc
    _ ≤ _ := hb
    _ ≤ _ := Nat.mul_le_mul_right _ hu
    _ = _ := by ac_rfl
end
end ET.LinkProof
