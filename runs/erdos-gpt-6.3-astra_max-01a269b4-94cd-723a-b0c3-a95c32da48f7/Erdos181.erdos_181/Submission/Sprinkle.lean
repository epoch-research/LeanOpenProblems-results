import Submission.Coins
import Submission.Parameters

/-!
# Local Hamming grouping

Choose a sparse independent set of centers. A star should have at most
`96*k` centers which meet it and at least `k` centers on its outer sphere.
The latter condition permits a strong estimate for the chance of missing
many specified directions at once. All these conditions have local support.
-/

noncomputable section
namespace Erdos181.Hamming
open Law Finset
variable {n r k : ℕ}

lemma choose_le (i : ℕ) (hi : i ≤ r) (h : 2*r ≤ n) : n.choose i ≤ n.choose r := by
  induction r with
  | zero => rw [show i = 0 by omega]
  | succ r ih =>
    rcases eq_or_lt_of_le hi with hh|hh
    · rw [hh]
    exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

def field (r : ℕ) (v : Vertex n) := sphere v r ∪ sphere v (r-2)

lemma card_field (h : 2*r ≤ n) (v : Vertex n) : #(field r v) ≤ 2 * n.choose r := by
  unfold field
  apply (card_union_le ..).trans
  rw [card_sphere, card_sphere,two_mul]
  exact Nat.add_le_add_left (choose_le _ (by omega) h) _

def sphereScope (h : 2*r ≤ n) : Scope (Vertex n) (Vertex n) (2*n.choose r) where
  uses := field r
  users := field r
  spec := by intro i j; simp [field,diff_comm i j]
  fwd := card_field h
  rev := card_field h

def avoiding (r : ℕ) (v : Vertex n) (s : Finset (Fin n)) :=
  (sphere v r).filter fun c ↦ Disjoint s (diff v c)

def sparseFails (r k : ℕ) (v : Vertex n) (w : Vertex n → Bool) : Prop :=
  #(kept (sphere v r) w) < k ∨ 96*k ≤ #(kept (field r v) w) ∨
    ∃ s ∈ powersetCard k univ, k ≤ #(kept (avoiding r v s) w)

def localChecks (k : ℕ) (h : 2*r ≤ n) : Tests (Vertex n) (Vertex n) Bool (2*n.choose r) where
  scope := sphereScope h
  bad := sparseFails r k
  reads v w z e := by
    have he : ∀ c ∈ field r v, w c = z c := e
    have he' : ∀ c ∈ sphere v r, w c = z c := fun _ hc ↦ he _ (mem_union_left _ hc)
    have hh s : kept (avoiding r v s) w = kept (avoiding r v s) z :=
      kept_congr _ _ _ fun _ hc ↦ he' _ (mem_filter.mp hc).1
    simp only [sparseFails, kept_congr _ _ _ he, kept_congr _ _ _ he', hh]

variable {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)

lemma miss_prob (v : Vertex n) (hm : n * ((n-k).choose r * p) ≤ 1/2) :
    (Law.pi fun _ ↦ coin hp hp').P (fun w ↦
        ∃ s ∈ powersetCard k univ, k ≤ #(kept (avoiding r v s) w)) ≤ 1/2^k := by
  let μ := Law.pi fun _ : Vertex n ↦ coin hp hp'
  let q (s : Finset (Fin n)) w := k ≤ #(kept (avoiding r v s) w)
  have he (s) (hs : s ∈ powersetCard k (univ : Finset (Fin n))) :
      μ.P (q s) ≤ ((n-k).choose r * p)^k := by
    have hc := sphere_avoiding v r s
    rw [(mem_powersetCard.mp hs).2] at hc
    exact (kept_upper hp hp' (avoiding r v s) k).trans_eq (by unfold avoiding; rw [hc])
  refine (P_exists μ (powersetCard k univ) q).trans ((sum_le_sum he).trans ?_)
  rw [sum_const, nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]
  calc
    _ ≤ (n:ℝ)^k * ((n-k).choose r * p)^k := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.choose_le_pow n k) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) hm _).trans_eq (by rw [div_pow,one_pow])

lemma sparse_prob (h : 2*r ≤ n) (v : Vertex n)
    (hc : n.choose r * p = 8 * k) (hm : n * ((n-k).choose r * p) ≤ 1/2) :
    (Law.pi fun _ ↦ coin hp hp').P (sparseFails r k v) ≤ 3/2^k := by
  let μ := Law.pi fun _ : Vertex n ↦ coin hp hp'
  have hu : #(field r v) * p ≤ 16 * k := by
    have hs := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (card_field h v)) hp
    push_cast at hs
    linarith
  have hh := few_kept hp hp' (sphere v r) (show 8 * (k:ℝ) ≤ #(sphere v r) * p by rw [card_sphere,hc])
  refine (P_or μ _ _).trans (le_trans (add_le_add hh
    ((P_or μ _ _).trans (add_le_add (many_kept hp hp' _ hu) (miss_prob hp hp' v hm)))) ?_)
  ring_nf
  exact le_rfl

include hp hp' in
lemma centers (h : 2*r ≤ n) (hc : n.choose r * p = 8 * k)
    (hm : n * ((n-k).choose r * p) ≤ 1/2)
    (hnum : (1 + (↑(2*n.choose r:ℕ):ℝ) * ↑(2*n.choose r:ℕ)) * (3/2^k) ≤ 1/4) :
    ∃ w : Vertex n → Bool, ∀ v, ¬ sparseFails r k v w := by
  obtain ⟨ν,hν,-⟩ := (localChecks k h).condition (fun _ ↦ coin hp hp')
    (fun v ↦ sparse_prob hp hp' h v hc hm) (by positivity) hnum
    (show (0:ℝ) ≤ 1 by norm_num) (t := 0) (by simp)
  obtain ⟨w, hw, _⟩ := exists_of_pos (by simp : 0 < ν.P (fun _ ↦ True))
  exact ⟨w,hν w hw⟩

/-- Given the outcome of the local tests, assign each covered point to one
of its centers. Uncovered points keep individual labels. -/
lemma sparse_group (hr : 2 ≤ r) (hn : 1 ≤ n)
    (w : Vertex n → Bool) (hw : ∀ v, ¬ sparseFails r k v w) :
    Nonempty (Labels n (128*k) (n^r+1)) := by
  classical
  let f (u : Vertex n) := if he : (kept (sphere u (r-1)) w).Nonempty then he.choose else u
  have hf u : f u ∈ kept (sphere u (r-1)) w ∨ f u = u := by
    unfold f
    split
    · next he => exact .inl he.choose_spec
    · exact .inr rfl
  refine ⟨f, ?_, fun v ↦ ?_⟩
  · intro v
    have sub : (univ.filter fun u ↦ f u = v) ⊆ insert v (sphere v (r-1)) := by
      intro u hu
      obtain rfl := (mem_filter.mp hu).2
      rcases hf u with h|h
      · refine mem_insert_of_mem (mem_sphere.mpr ?_)
        rw [diff_comm]
        exact mem_sphere.mp (mem_kept.mp h).1
      · exact mem_insert.mpr (.inl h.symm)
    refine (card_le_card sub).trans ((card_insert_le _ _).trans ?_)
    rw [card_sphere]
    exact Nat.add_le_add_right ((Nat.choose_le_pow ..).trans
      (pow_le_pow_right₀ hn (by omega))) _
  let s := univ.filter fun i ↦ ¬(kept (sphere (star v i) (r-1)) w).Nonempty
  have hs : #s < k := by
    by_contra! h
    obtain ⟨t,ht,hk⟩ := exists_subset_card_eq h
    have hsub : kept (sphere v r) w ⊆ kept (avoiding r v t) w := by
      intro c hc
      obtain ⟨hc,he⟩ := mem_kept.mp hc
      refine mem_kept.mpr ⟨mem_filter.mpr ⟨hc,disjoint_left.mpr ?_⟩,he⟩
      intro i hi hi'
      exact (mem_filter.mp (ht hi)).2 ⟨c,mem_kept.mpr ⟨mem_sphere.mpr
        (star_covered.mpr (.inl ⟨(mem_sphere.mp hc).trans (by omega),hi'⟩)),he⟩⟩
    exact hw v (.inr (.inr ⟨t, mem_powersetCard.mpr ⟨subset_univ _,hk⟩,
      (le_of_not_gt (fun h ↦ hw v (.inl h))).trans (card_le_card hsub)⟩))
  have hsub : univ.image (f ∘ star v) ⊆ kept (field r v) w ∪ s.image (f ∘ star v) := by
    intro c hc
    obtain ⟨i, hi,rfl⟩ := mem_image.mp hc
    by_cases hm : (kept (sphere (star v i) (r-1)) w).Nonempty
    · apply mem_union_left
      have hmem : f (star v i) ∈ kept (sphere (star v i) (r-1)) w := by
        simpa only [f,dif_pos hm] using hm.choose_spec
      obtain ⟨hc,he⟩ := mem_kept.mp hmem
      have h := star_covered.mp (mem_sphere.mp hc)
      refine mem_kept.mpr ⟨?_,he⟩
      simp only [field, mem_union, mem_sphere, Function.comp_apply]
      rcases h with ⟨h,-⟩|⟨h,-⟩ <;> omega
    · exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hm⟩,rfl⟩)
  have ht : #(kept (field r v) w) < 96*k := lt_of_not_ge fun h ↦ hw v (.inr (.inl h))
  exact (card_le_card hsub).trans ((card_union_le ..).trans
    ((Nat.add_le_add ht.le (card_image_le.trans hs.le)).trans (by omega)))

end Erdos181.Hamming
