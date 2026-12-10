import Submission.CapSamplingCounting

/-! Deterministic star sampling in a positive-density set. -/
namespace Cap713.Sample
open SimpleGraph Finset Filter
open scoped Classical
noncomputable section

/-- A bounded list and all its neighbors. -/
def fence {n : ℕ} (G : Graph n) (L : Finset (Fin n)) := L ∪ L.biUnion (fun x => G.neighborFinset x)

lemma in_fence {n} (G : Graph n) {L : Finset (Fin n)} {z : Fin n} (hz : z ∈ L) :
    z ∈ fence G L := mem_union_left _ hz
lemma adj_in_fence {n} (G : Graph n) {L : Finset (Fin n)} {z x : Fin n} (hz : z ∈ L)
    (ha : G.Adj x z) : x ∈ fence G L :=
  mem_union_right _ (mem_biUnion.mpr ⟨z,hz,(G.mem_neighborFinset _ _).mpr ha.symm⟩)
lemma fence_size {n} (G : Graph n) (L : Finset (Fin n)) (D : ℝ) (hD : ∀ v, G.degree v ≤ D) :
    size (fence G L) ≤ size L * (1+D) := by
  have h := size_biUnion L (fun x => G.neighborFinset x) D (fun x _ => hD x)
  rw [mul_add, mul_one]; exact (size_union_le ..).trans (add_le_add le_rfl h)

lemma hot_refl {n} (G : Graph n) (τ : ℝ) (z : Fin n) : z ∈ hot G τ z := by simp [hot]
lemma fence_slice {n} (G : Graph n) (L : Finset (Fin n)) (eta : ℝ) (c : Fin n)
    (hc : c ∉ L.biUnion (hot G eta)) :
    size (G.neighborFinset c ∩ fence G L) ≤ size L * (1+eta*Real.sqrt n) := by
  have hsmall (z) (hz : z ∈ L) : size (G.neighborFinset c ∩ G.neighborFinset z) ≤ eta*Real.sqrt n := by
    have he : c ∉ hot G eta z := fun h => hc (mem_biUnion.mpr ⟨z,hz,h⟩)
    have hne : z ≠ c := by rintro rfl; exact he (hot_refl ..)
    have hlt : (code G z c : ℝ) < eta * Real.sqrt n := lt_of_not_ge fun h =>
      he (mem_insert_of_mem <| mem_filter.mpr ⟨mem_univ _,h⟩)
    simpa [code, hne, pool, inter_comm, size] using hlt.le
  rw [fence, inter_union_distrib_left, inter_biUnion]
  have h := size_biUnion L (fun z => G.neighborFinset c ∩ G.neighborFinset z) _ hsmall
  have ht : size (G.neighborFinset c ∩ L) ≤ size L := size_mono inter_subset_right
  rw [mul_add, mul_one]; exact (size_union_le ..).trans (add_le_add ht h)

lemma sqrt_eventually (e B : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, B < e * Real.sqrt n := by
  filter_upwards [(Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop (B/e)] with n hn
  exact (div_lt_iff₀' he).mp hn

/-- Markov counting: a family of forbidden lists with small total size excludes
few labels if we only forbid labels occurring *very many* times. -/
lemma heavy_size {V : Type*} [Fintype V] (f : V → ℝ) {F B : ℝ} (hF : 0 < F)
    (hf : ∀ v, 0 ≤ f v) (hsum : ∑ v, f v ≤ B*F) :
    size (univ.filter fun v => F < f v) ≤ B := by
  let H := univ.filter fun v => F < f v
  apply (mul_le_mul_iff_left₀ hF).mp
  calc
    size H * F = ∑ _v ∈ H, F := by simp [size]
    _ ≤ ∑ v ∈ H, f v := sum_le_sum fun v hv => (mem_filter.mp hv).2.le
    _ ≤ ∑ v, f v := sum_le_univ_sum_of_nonneg hf
    _ ≤ _ := hsum

/-- Rich centers have linearly many choices; removing centers forbidden too often
still leaves room for all stars. -/
lemma pick_centers {V : Type*} [DecidableEq V] [Fintype V] (k : ℕ) (rich P : Finset V)
    (f : V → ℝ) (F p : ℝ) (hF : 0 < F) (hf : ∀ v, 0 ≤ f v)
    (hmass : ∑ v, f v ≤ p * F) (hrich : k + size P + p ≤ size rich) :
    ∃ c : Fin k ↪ V, ∀ j, c j ∈ rich ∧ c j ∉ P ∧ f (c j) ≤ F := by
  let H := univ.filter fun v => F < f v
  let A := (rich \ H) \ P
  have hA : (k : ℝ) ≤ size A := by
    have hH := heavy_size f hF hf hmass
    change size H ≤ p at hH
    linarith [size_sdiff (S := rich) (T := H), size_sdiff (S := rich \ H) (T := P)]
  unfold size at hA
  have hnat : Fintype.card (Fin k) ≤ A.card := by simpa [size] using (show k ≤ A.card by exact_mod_cast hA)
  obtain ⟨c,hc⟩ := Function.Embedding.exists_of_card_le_finset hnat
  refine ⟨c, fun j => ?_⟩
  have h := mem_sdiff.mp (show c j ∈ A from hc ⟨j,rfl⟩)
  obtain ⟨hr,hh⟩ := mem_sdiff.mp h.1
  exact ⟨hr,h.2,le_of_not_gt fun hbad => hh (mem_filter.mpr ⟨mem_univ _,hbad⟩)⟩

set_option maxHeartbeats 1500000 in
/-- Uniform star selection in any linear-size set of positive-degree vertices. The number
of leaves is arbitrary but fixed; `group` indicates to which center each is adjacent.
The list `L x` and its neighborhood are avoided (in one orientation) for every two leaves.
All centers avoid every leaf's list. Isolates outside `S` are harmless. -/
theorem eventually_stars {I : Type*} [Fintype I] {k : ℕ} (group : I → Fin k)
    (ε a b : ℝ) (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b)
    (M P₀ : ℕ) (C : ℝ → ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Graph n) (S P : Finset (Fin n)) (L : Fin n → Finset (Fin n)),
      ε * n ≤ size S → size P ≤ P₀ → (∀ x ∈ S, a * Real.sqrt n ≤ G.degree x) →
      (∀ x, G.degree x ≤ b * Real.sqrt n) → (∀ x ∈ S, size (L x) ≤ M) →
      (∀ r : ℝ, 0 < r → ∀ x, (hot G r x).card ≤ C r) →
      ∃ (c : Fin k ↪ Fin n) (f : I → Fin n), (∀ j, c j ∉ P) ∧ (∀ i, f i ∈ S) ∧
        (∀ i, G.Adj (f i) (c (group i))) ∧ (∀ j i, c j ∉ L (f i)) ∧
        ∀ i j, i ≠ j → f j ∉ fence G (L (f i)) ∨ f i ∉ fence G (L (f j)) := by
  classical
  let q := ε*a/2
  have hq : 0 < q := by dsimp [q]; positivity
  let ρ := q/b
  have hρ : 0 < ρ := div_pos hq hb
  let m : ℝ := Fintype.card I * (M:ℝ)
  have hm : 0 ≤ m := by dsimp [m]; positivity
  let r := (q/2)/(1+m)
  have hr : 0 < r := by dsimp [r]; positivity
  have hmr : m*r ≤ q/2 := by
    calc
      _ ≤ (1+m)*r := by gcongr; linarith
      _ = _ := by dsimp [r]; field_simp
  let E : ℝ := (M:ℝ) * C r
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let F := (E+1)/(ρ/2)
  have hF : 0 < F := by dsimp [F]; positivity
  have hFE : E ≤ (ρ/2)*F := by
    rw [show ρ/2 * F = E+1 by dsimp [F]; field_simp]; linarith
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop ((k+P₀:ℝ)/(ρ/2)),
    sqrt_eventually (q/2) (m+k*F) (half_pos hq), eventually_gt_atTop (0:ℕ)] with n hn₁ hn₂ hn₀
  intro G S P L hS hP hd hD hL hC
  let : Nonempty (Fin n) := ⟨⟨0,hn₀⟩⟩
  let Q := Real.sqrt n
  have hQ : 0 < Q := Real.sqrt_pos.2 (by exact_mod_cast hn₀)
  let rich := univ.filter fun v => q*Q ≤ size (S ∩ G.neighborFinset v)
  have hrich : ρ*n ≤ size rich := by
    have hident (v : Fin n) : S.filter (fun x => v ∈ G.neighborFinset x) = S ∩ G.neighborFinset v := by
      ext x; simp [G.adj_comm]
    have hsum := sum_size_fibers S (fun x => G.neighborFinset x)
    have hmass : ε*n*(a*Q) ≤ ∑ v, size (S ∩ G.neighborFinset v) := by
      calc
        _ ≤ size S * (a*Q) := mul_le_mul_of_nonneg_right hS (mul_nonneg ha.le hQ.le)
        _ = ∑ _x ∈ S, a*Q := by simp [size]
        _ ≤ ∑ x ∈ S, size (G.neighborFinset x) := sum_le_sum hd
        _ = _ := hsum.symm.trans <| sum_congr rfl (fun v _ => show size (S.filter (fun x => v ∈ G.neighborFinset x)) = size (S ∩ G.neighborFinset v) from congrArg size (hident v))
    have hpop := sum_popular (fun v => size (S ∩ G.neighborFinset v)) (mul_nonneg hq.le hQ.le)
      (fun v => (size_mono inter_subset_right).trans (show size (G.neighborFinset v) ≤ b*Q from hD v))
    simp only [Fintype.card_fin] at hpop
    change _ ≤ (n:ℝ)*(q*Q) + size rich * (b*Q) at hpop
    apply (mul_le_mul_iff_left₀ (mul_pos hb hQ)).mp
    have hid : ρ*n*(b*Q) + n*(q*Q) = ε*n*(a*Q) := by dsimp [ρ,q]; field_simp; ring
    linarith
  let bad (v : Fin n) := S.filter fun x => v ∈ (L x).biUnion (hot G r)
  have hsum : ∑ v, size (bad v) ≤ (ρ/2*n)*F := by
    rw [show ∑ v, size (bad v) = ∑ x ∈ S, size ((L x).biUnion (hot G r)) from sum_size_fibers S (fun x => (L x).biUnion (hot G r))]
    calc
      _ ≤ ∑ _x ∈ S, E := by
        apply sum_le_sum; intro x hx
        exact (size_biUnion _ _ (C r) (fun z _ => by unfold size; exact_mod_cast hC r hr z)).trans
          (mul_le_mul_of_nonneg_right (hL x hx) (Nat.cast_nonneg _))
      _ = size S * E := by simp [size]
      _ ≤ (n:ℝ) * E := by gcongr; simpa using size_le_univ S
      _ ≤ (n:ℝ)*((ρ/2)*F) := by gcongr
      _ = _ := by ring
  have hmany : (k:ℝ) + size P + ρ/2*n ≤ size rich := by
    have h := (div_lt_iff₀' (half_pos hρ)).mp hn₁
    linarith
  obtain ⟨c,hc⟩ := pick_centers k rich P (fun v => size (bad v)) F _ hF (fun _ => size_nonneg _) hsum hmany
  let drop := (univ : Finset (Fin k)).biUnion fun j => bad (c j)
  have hdrop : size drop ≤ (k:ℝ)*F := by
    simpa [drop] using size_biUnion (univ : Finset (Fin k)) (fun j => bad (c j)) F (fun j _ => (hc j).2.2)
  let A (i : I) := (S ∩ G.neighborFinset (c (group i))) \ drop
  have hgood {i : I} {x : Fin n} (hx : x ∈ A i) (j) : c j ∉ (L x).biUnion (hot G r) := by
    intro he
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1,he⟩⟩)
  have hlarge (i : I) : Fintype.card I * ((M:ℝ)*(1+r*Q)) < size (A i) := by
    have hh := (mem_filter.mp (hc (group i)).1).2
    have hlow := size_sdiff (S := S ∩ G.neighborFinset (c (group i))) (T := drop)
    change _ ≤ size (A i) at hlow
    change m+k*F < q/2*Q at hn₂
    have hmul := mul_le_mul_of_nonneg_right hmr hQ.le
    change q*Q ≤ _ at hh
    dsimp only [m] at hn₂ hmul
    linarith
  have hsmall (i l : I) (x : Fin n) (hx : x ∈ A l) : size (A i ∩ fence G (L x)) ≤ M*(1+r*Q) := by
    have hsub : A i ⊆ G.neighborFinset (c (group i)) := fun z hz => (mem_inter.mp (mem_sdiff.mp hz).1).2
    calc
      _ ≤ size (G.neighborFinset (c (group i)) ∩ fence G (L x)) := size_mono (inter_subset_inter_right hsub)
      _ ≤ size (L x)*(1+r*Q) := fence_slice _ _ _ _ (hgood hx _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hL x (mem_inter.mp (mem_sdiff.mp hx).1).1) (by positivity)
  obtain ⟨f,hf,hsep⟩ := select_rows A (fun x => fence G (L x)) _ (by positivity) hlarge hsmall
  refine ⟨c,f,fun j => (hc j).2.1, fun i => (mem_inter.mp (mem_sdiff.mp (hf i)).1).1, ?_, ?_, hsep⟩
  · intro i; exact ((G.mem_neighborFinset _ _).mp (mem_inter.mp (mem_sdiff.mp (hf i)).1).2).symm
  · intro j i he; exact hgood (hf i) j (mem_biUnion.mpr ⟨c j,he,hot_refl ..⟩)

end
end Cap713.Sample
