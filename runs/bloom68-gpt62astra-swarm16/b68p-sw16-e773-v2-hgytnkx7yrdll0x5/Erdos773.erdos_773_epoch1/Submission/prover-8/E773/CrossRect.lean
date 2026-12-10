import Submission.E773.TwoFreq

/-! # Cross-multiplication and the second anchor

From separated descriptions of `P m * u m n` and `Q n * u m n` on a dense
bipartite graph, get a dense graph with the anchored cross relation. Every
retained row has many neighbors in the *original* graph of separated phases.
-/
noncomputable section
namespace E773.CrossRect
open Finset E773.TwoFreq Complex
open scoped BigOperators
variable {α β : Type*}

/-- Number of edges on one fixed row. -/
def degree (E : Finset (α × β)) (m : α) : ℕ := by
  classical exact (E.filter (fun p => p.1=m)).card

open Classical in
lemma degree_eq {E : Finset (α × β)} {M : Finset α} {S : Finset β}
    (hE : E⊆ M ×ˢ S) (m : α) :
    degree E m = (S.filter (fun n => (m,n) ∈ E)).card := by
  classical
  unfold degree
  exact card_bij' (fun p _ => p.2) (fun n _ => (m,n)) (by
    rintro ⟨r,n⟩ hx; obtain ⟨he,hm⟩ := mem_filter.mp hx
    change r=m at hm; subst r
    exact mem_filter.mpr ⟨(mem_product.mp (hE he)).2,he⟩)
    (by intro n hn; exact mem_filter.mpr ⟨(mem_filter.mp hn).2,rfl⟩)
    (by rintro ⟨m',n⟩ hp; obtain ⟨hp,rfl⟩ := mem_filter.mp hp; rfl) (by simp)

lemma degree_mono {E T : Finset (α × β)} (h : T⊆E) (m : α) : degree T m ≤ degree E m := by
  classical exact card_le_card (filter_subset_filter _ h)

lemma card_eq_sum_degree {T : Finset (α × β)} {M : Finset α} {S : Finset β} (h : T⊆M ×ˢ S) :
    T.card = ∑ m∈M, degree T m := by
  classical exact card_eq_sum_card_fiberwise (fun _ hp => (mem_product.mp (h hp)).1)

/-- Delete edges on rows whose original degree is below half the density bound. -/
lemma trim_rows {M : Finset α} {S : Finset β} {T E : Finset (α×β)} (hT : T ⊆ E)
    (hE : E ⊆ M ×ˢ S) {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ*(M.card:ℝ)*S.card ≤ T.card) :
    ∃ U ⊆ T, δ/2*(M.card:ℝ)*S.card ≤ U.card ∧
      ∀ m n, (m,n)∈U → δ/2*(S.card:ℝ) ≤ degree E m := by
  classical
  let good := fun (p : α×β) => δ/2*(S.card:ℝ) ≤ degree E p.1
  let Z := T.filter (fun p => ¬ good p)
  have hz : Z ⊆ T := filter_subset ..
  have hb m : (degree Z m : ℝ) ≤ δ/2*S.card := by
    by_cases h : δ/2*(S.card:ℝ) ≤ degree E m
    · have : degree Z m = 0 := by
        apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
        intro p hp; obtain ⟨hp,hpm⟩ := mem_filter.mp hp
        exact (mem_filter.mp hp).2 (by simpa [good,hpm] using h)
      simp only [this, Nat.cast_zero]; positivity
    · exact (show (degree Z m:ℝ)≤degree E m by exact_mod_cast degree_mono (hz.trans hT) m).trans
        (le_of_not_ge h)
  have H : (Z.card:ℝ) ≤ (M.card:ℝ)*(δ/2*S.card) := by
    rw [card_eq_sum_degree ((hz.trans hT).trans hE), Nat.cast_sum]
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (fun m (_:m∈M) => hb m))
  refine ⟨T.filter good, filter_subset .., ?_, fun m n hp => (mem_filter.mp hp).2⟩
  have he := card_filter_add_card_filter_not (s:=T) good
  have he' : ((T.filter good).card:ℝ)+Z.card = T.card := by exact_mod_cast he
  linarith

/-- Anchored filled rectangles, with no frequency information required. -/
theorem anchor (M : Finset α) (S : Finset β) (E : Finset (α×β)) (hM : M.Nonempty)
    (hS : S.Nonempty) (hE : E ⊆ M ×ˢ S) {δ:ℝ} (hδ : 0<δ)
    (hd : δ*(M.card:ℝ)*S.card ≤ E.card) :
    ∃ m₀∈M, ∃ n₀∈S, ∃ T⊆E, δ^4/4*(M.card:ℝ)*S.card ≤ T.card ∧
      ∀ m n, (m,n)∈T → corners E m m₀ n n₀ ∧ δ^4/4*(S.card:ℝ) ≤ degree E m := by
  classical
  let w := fun m n => if (m,n)∈E then (1:ℂ) else 0
  have hex : (𝔼 m∈M, 𝔼 n∈S, w m n) = (E.card:ℂ)/((M.card:ℂ)*(S.card:ℂ)) := by
    rw [← expect_product' _ _ w,expect_eq_sum_div_card]
    dsimp only [w]
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hE,card_product,Nat.cast_mul]
  have he : δ ≤ ‖𝔼 m∈M, 𝔼 n∈S, w m n‖ := by
    rw [hex]; simp only [norm_div,norm_mul,Complex.norm_natCast]
    apply (le_div_iff₀ (mul_pos (by exact_mod_cast hM.card_pos) (by exact_mod_cast hS.card_pos))).2
    simpa [mul_assoc] using hd
  let Z := Ico (0:ℤ) (0+1)
  have hZ : Z.Nonempty := ⟨0, mem_Ico.mpr (by norm_num)⟩
  obtain ⟨m₀,hm₀,n₀,hn₀,R,_hR,hc,hr⟩ := of_cut M S E hM hS (a:=0) (L:=1) (by decide) w
    (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) (by simp [w])
    (by intro m n; by_cases h:(m,n)∈E <;> simp [w,h]) (by simp) (by simp) hδ (by
      change δ ≤ ‖𝔼 z∈Z ×ˢ Z, _‖
      simpa only [kernel,zero_mul,Erdos773.Dirichlet.e_zero,mul_one,one_mul,
        expect_const (hZ.product hZ)] using he)
  have hrs : R⊆E := fun p hp => (hr p.1 p.2 hp).1.1
  obtain ⟨T,hT,hc',ht⟩ := trim_rows hrs hE (by positivity) hc
  refine ⟨m₀,hm₀,n₀,hn₀,T,hT.trans hrs,?_,?_⟩
  · convert hc' using 1; ring
  · intro m n hmn; exact ⟨(hr m n (hT hmn)).1, by convert ht m n hmn using 1; ring⟩

lemma near_int_mul {z x : ℝ} (k : ℤ) (h : near z x) : near (|(k:ℝ)| *z) ((k:ℝ)*x) := by
  obtain ⟨a,ha⟩ := h; refine ⟨k*a, ?_⟩
  rw [Int.cast_mul, ←mul_sub, abs_mul]; gcongr

lemma near_mono {u v x : ℝ} (h : near u x) (h' : u ≤ v) : near v x := by
  obtain ⟨k,hk⟩ := h; exact ⟨k,hk.trans h'⟩

/-- Cross-multiply two approximately separated phases without any denominators. -/
theorem one_edge {ρ W u A B C D : ℝ} {P Q : ℤ} (hρ : 0≤ρ) (hP : |(P:ℝ)|≤W) (hQ : |(Q:ℝ)|≤W)
    (h₁ : near ρ ((P:ℝ)*u-A-B)) (h₂ : near ρ ((Q:ℝ)*u-C-D)) :
    near (2*W*ρ) ((Q:ℝ)*(A+B)-(P:ℝ)*(C+D)) := by
  have h := (near_int_mul P h₂).sub (near_int_mul Q h₁)
  have hle : |(P:ℝ)| * ρ + |(Q:ℝ)| * ρ ≤ 2*W*ρ := by
    calc
      _ ≤ W*ρ + W*ρ := add_le_add (mul_le_mul_of_nonneg_right hP hρ) (mul_le_mul_of_nonneg_right hQ hρ)
      _ = _ := by ring
  apply near_mono _ hle
  convert h using 1; ring

/-- The anchored cross relation, together with the original row degrees. -/
theorem cross (M : Finset α) (S : Finset β) (E : Finset (α×β)) (hM : M.Nonempty)
    (hS : S.Nonempty) (hE : E ⊆ M ×ˢ S) {δ:ℝ} (hδ : 0<δ) (hd : δ*(M.card:ℝ)*S.card ≤ E.card)
    (P : α → ℤ) (Q : β → ℤ) (u : α → β → ℝ) (A : α → ℝ) (B : β → ℝ) (C : α → ℝ) (D : β → ℝ)
    {W ρ : ℝ} (hρ : 0≤ρ) (hP : ∀m∈M, |(P m:ℝ)|≤W) (hQ : ∀n∈S, |(Q n:ℝ)|≤W)
    (h₁ : ∀ m n, (m,n)∈E → near ρ ((P m:ℝ)*u m n - A m - B n))
    (h₂ : ∀ m n, (m,n)∈E → near ρ ((Q n:ℝ)*u m n - C m - D n)) :
    ∃ m₀∈M, ∃ n₀∈S, ∃ T⊆E, δ^4/4*(M.card:ℝ)*S.card ≤ T.card ∧
      ∀ m n, (m,n)∈T → corners E m m₀ n n₀ ∧ δ^4/4*(S.card:ℝ) ≤ degree E m ∧
        near (8*W*ρ) (((Q n:ℝ)-Q n₀)*(A m - A m₀)-((P m:ℝ)-P m₀)*(D n-D n₀)) := by
  obtain ⟨m₀,hm₀,n₀,hn₀,T,hT,hc,ht⟩ := anchor M S E hM hS hE hδ hd
  refine ⟨m₀,hm₀,n₀,hn₀,T,hT,hc,?_⟩
  have hcross m n (he : (m,n)∈E) := one_edge hρ (hP _ (mem_product.mp (hE he)).1)
    (hQ _ (mem_product.mp (hE he)).2) (h₁ m n he) (h₂ m n he)
  intro m n he
  obtain ⟨hbox,hdeg⟩ := ht _ _ he
  obtain ⟨h₀₀,h₀₁,h₁₀,h₁₁⟩ := hbox
  refine ⟨⟨h₀₀,h₀₁,h₁₀,h₁₁⟩,hdeg,?_⟩
  convert (((hcross _ _ h₀₀).sub (hcross _ _ h₀₁)).sub (hcross _ _ h₁₀)).add (hcross _ _ h₁₁) using 1 <;> ring

end E773.CrossRect
#print axioms E773.CrossRect.anchor
#print axioms E773.CrossRect.cross
