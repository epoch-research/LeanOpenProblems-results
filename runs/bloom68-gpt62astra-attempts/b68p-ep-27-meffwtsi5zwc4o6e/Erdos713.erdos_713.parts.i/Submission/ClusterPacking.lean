import Submission.ClusterModel
import Submission.ClusterVolume

/-! Packing of local charts on the host. The enlarged balls cover the good centres,
whereas the smaller charts themselves are disjoint. -/
namespace E713.Cluster
open Finset SimpleGraph Gate
open scoped Classical
noncomputable section
variable {n k M : ℕ} {G : SimpleGraph (Fin n)} {τ β a η : ℝ}

/-- Maximum-cardinality separated set, enumerated by an ordinary finite index. -/
private theorem centres (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ (N : ℕ) (b : Fin N → Fin n), (∀ i, b i ∈ A) ∧
      (∀ i j, i ≠ j → ρ < gap G (b i) (b j)) ∧ A ⊆ univ.biUnion (fun i => ball G (b i) ρ) := by
  let Q := A.powerset.filter fun T => ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ρ < gap G i j
  have empty : ∅ ∈ Q := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩
  obtain ⟨T,hT,maximal⟩ := Q.exists_max_image Finset.card ⟨_,empty⟩
  have sub : T ⊆ A := mem_powerset.mp (mem_filter.mp hT).1
  have sep := (mem_filter.mp hT).2
  have hit (x) (hx : x ∈ A) : ∃ t ∈ T, gap G t x ≤ ρ := by
    by_contra! far
    have nx : x ∉ T := fun hin => (far x hin).not_ge (by simpa using hρ)
    have admiss : insert x T ∈ Q := by
      apply mem_filter.mpr; refine ⟨mem_powerset.mpr (insert_subset hx sub),?_⟩
      intro i hi j hj ne
      rcases mem_insert.mp hi with eq|hi
      · subst i; have hj' := (mem_insert.mp hj).resolve_left ne.symm
        rw [gap_comm]; exact far j hj'
      rcases mem_insert.mp hj with eq|hj
      · subst j; exact far i hi
      exact sep i hi j hj ne
    simpa [card_insert_of_notMem nx] using maximal _ admiss
  let e := (Fintype.equivFin T).symm
  let b (i : Fin (Fintype.card T)) := (e i).val
  have inj : Function.Injective b := fun i j eq => e.injective (Subtype.ext eq)
  refine ⟨_,b,fun i => sub (e i).prop,fun i j ne => sep _ (e i).prop _ (e j).prop (inj.ne ne),?_⟩
  intro x hx; obtain ⟨t,ht,dist⟩ := hit x hx
  obtain ⟨i,ei⟩ := e.surjective ⟨t,ht⟩
  apply mem_biUnion.mpr; refine ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  simpa only [b,ei] using dist

/-- Convert counts of centres and chart volumes into an absolute uncovered-vertex budget. -/
private theorem balance {v t z g a : ℝ} (ha : 0 ≤ a) (small : a ≤ 1/100) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (goodLo : (1-2*a^2)*v ≤ g) (balls : g ≤ (1+20*a)*t) (charts : (1-7*a)*t ≤ z) (inside : z ≤ v) :
    v-z ≤ 56*a*v := by
  have size : t ≤ 2*v := by
    nlinarith only [charts,inside,mul_le_mul_of_nonneg_right (show 7*a ≤ 1/2 by linarith) ht]
  have sq : a^2 ≤ a := by nlinarith only [mul_nonneg ha (show 0 ≤ 1-a by linarith)]
  nlinarith only [goodLo,balls,charts,mul_le_mul_of_nonneg_left size ha,mul_le_mul_of_nonneg_right sq hv]

/-- Finite packing result, with the original vertex set in every field of `Input`. -/
theorem pack (P : Prepared G k τ β) (H : Bounds G k M τ β a (Quotient.d0 k n))
    (hβ : 0 ≤ β) (tiny : 8*β ≤ (a^2)^2) (acc : 60*a ≤ η) :
    ∃ (N : ℕ) (C : Fin N → Finset (Fin n)), Quotient.Input (k := k) G C η := by
  let D := Quotient.d0 k n
  let A := good G k τ β (a^2) D
  have hD : 0 < D := H.dpos
  have ha := H.pos
  obtain ⟨N,b,hb,separated,covers⟩ := centres G A (ρ := 8*a*D) (by positivity)
  choose C chart using fun i => local_model H (hb i)
  have dis (i j : Fin N) (ne : i ≠ j) : Disjoint (C i) (C j) := by
    apply Finset.disjoint_left.mpr; intro w hi hj
    have tri := gap_triangle G (b i) w (b j); rw [gap_comm G w (b j)] at tri
    linarith only [tri,(chart i).radius w hi,(chart j).radius w hj,separated i j ne]
  have upper : (A.card : ℝ) ≤ (1+20*a)*((N : ℝ)*r k) := calc
    _ ≤ ((univ.biUnion (fun i => ball G (b i) (8*a*D))).card : ℝ) := Nat.cast_le.mpr (card_le_card covers)
    _ ≤ ∑ i, ((ball G (b i) (8*a*D)).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _ : Fin N, (1+20*a)*r k := sum_le_sum fun i _ => volume H (hb i)
    _ = _ := by simp; ring
  have lower : (1-7*a)*((N : ℝ)*r k) ≤ ((Quotient.cover C).card : ℝ) := calc
    _ = ∑ _ : Fin N, (1-7*a)*r k := by simp; ring
    _ ≤ ∑ i, ((C i).card : ℝ) := sum_le_sum fun i _ => (chart i).lo
    _ = _ := Quotient.card_cover C dis
  have inside : ((Quotient.cover C).card : ℝ) ≤ n := by exact_mod_cast (card_le_univ (Quotient.cover C)).trans_eq (Fintype.card_fin n)
  have goodLo : (1-2*a^2)*n ≤ (A.card : ℝ) := many_good G P hβ (sq_pos_of_pos ha) tiny H.dpos
  have outside := balance ha.le H.small (Nat.cast_nonneg n) (mul_nonneg (Nat.cast_nonneg N) H.rpos.le) goodLo upper lower inside
  have part : ((univ \ Quotient.cover C).card : ℝ) + (Quotient.cover C).card = n := by
    exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ (Quotient.cover C))).trans (by simp)
  have be : β ≤ η := H.beta.trans (H.sq_le.trans (by linarith only [acc,ha]))
  refine ⟨N,C,P.free,dis,?_,?_,?_,?_,?_,?_,fun i => (chart i).supply,?_⟩
  · intro i; exact (mul_le_mul_of_nonneg_right (by linarith only [acc,ha]) H.rpos.le).trans (chart i).lo
  · intro i; exact (chart i).hi.trans (mul_le_mul_of_nonneg_right (by linarith only [acc,ha]) H.rpos.le)
  · nlinarith only [part,outside,mul_le_mul_of_nonneg_right (show 56*a ≤ η by linarith only [ha,acc]) (Nat.cast_nonneg (α := ℝ) n)]
  · intro i x hx y hy
    change gap G x y ≤ η*D
    have tri := gap_triangle G x (b i) y; rw [gap_comm G x (b i)] at tri
    nlinarith only [tri,(chart i).radius x hx,(chart i).radius y hy,
      mul_le_mul_of_nonneg_right (show 8*a ≤ η by linarith only [ha,acc]) hD.le]
  · intro x; exact (P.degree x).trans (mul_le_mul_of_nonneg_right (by linarith only [be]) hD.le)
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [be]) (Nat.cast_nonneg n)) hD.le).trans P.many
  · exact P.light.trans (mul_le_mul_of_nonneg_right be (sq_nonneg _))

end
end E713.Cluster
