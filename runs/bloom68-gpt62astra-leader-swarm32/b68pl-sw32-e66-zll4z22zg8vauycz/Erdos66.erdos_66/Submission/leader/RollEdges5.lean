import Submission.RollFinal5
import Submission.RollCount18

/-! # Testing only graphs realized at actual target sites

The two totals of an activated edge packet (real count and independent center)
depend only on its pushed-forward key-pair multiplicities. Thus one need test
only one actual target per distinct matrix, separately for each near slice.
The probability model uses the one common actual key table at the horizon.
-/

open Finset Filter AdditiveCombinatorics
open scoped Topology
namespace Erdos66.Bern
variable {I : Type*} [Fintype I] {rates : I → ℝ}

lemma prob_exists_mem_le_sum {ι : Type*} (hr : Valid rates) (S : Finset ι)
    (P : ι → (I → Bool) → Prop) :
    prob rates (fun b ↦ ∃ i ∈ S, P i b) ≤ ∑ i ∈ S, prob rates (P i) := by
  classical
  calc _ ≤ prob rates (fun b ↦ ∃ i : S, P i.val b) := prob_mono hr <| by
            rintro b ⟨i, hi, hb⟩; exact ⟨⟨i,hi⟩,hb⟩
       _ ≤ _ := by rw [← sum_coe_sort S (fun i ↦ prob rates (P i))]; exact prob_exists_le_sum hr _

lemma prob_or_le_add (hr : Valid rates) (P Q : (I → Bool) → Prop) :
    prob rates (fun b ↦ P b ∨ Q b) ≤ prob rates P + prob rates Q := by
  let F : Bool → (I → Bool) → Prop := fun i ↦ if i then P else Q
  calc _ ≤ prob rates (fun b ↦ ∃ i, F i b) := prob_mono hr (by
            rintro b (h|h); exact ⟨true,h⟩; exact ⟨false,h⟩)
       _ ≤ ∑ i, prob rates (F i) := prob_exists_le_sum hr F
       _ = _ := by simp [F]

/-- Finite union over realized features, not over all sites. Features not
realized at the truncated horizon need not satisfy a tail bound. -/
lemma prob_exists_image_le {ι τ : Type*} [DecidableEq τ] (hr : Valid rates)
    (S : Finset ι) (f : ι → τ) (P : ι → (I → Bool) → Prop) (p : ℝ)
    (hinv : ∀ i ∈ S, ∀ j ∈ S, f i = f j → P i = P j)
    (hp : ∀ i ∈ S, prob rates (P i) ≤ p) :
    prob rates (fun b ↦ ∃ i ∈ S, P i b) ≤ ((S.image f).card : ℝ) * p := by
  classical
  let T := S.image f
  have hv (u : T) : ∃ i ∈ S, f i = u.val := mem_image.mp u.prop
  choose r hrmem heq using hv
  calc _ ≤ prob rates (fun b ↦ ∃ u : T, P (r u) b) := prob_mono hr (by
            rintro b ⟨i,hi,hb⟩
            let u : T := ⟨f i,mem_image_of_mem _ hi⟩
            exact ⟨u, hinv i hi (r u) (hrmem u) (heq u).symm ▸ hb⟩)
       _ ≤ ∑ u : T, prob rates (P (r u)) := prob_exists_le_sum hr _
       _ ≤ ∑ _u : T, p := sum_le_sum fun u _ ↦ hp _ (hrmem u)
       _ = _ := by simp [T,nsmul_eq_mul]
end Erdos66.Bern

namespace Erdos66.Roll.Model
open scoped Classical
variable (M : Model)

/-- The input off-diagonal center from the graph deviation theorem. -/
noncomputable def packetCenter (rate : Key → ℝ) (t s : ℕ) (E : Finset (ℕ × ℕ)) : ℝ :=
  ∑ e ∈ E, rate (M.key t e.1) * rate (M.key s e.2)

/-- Two packets with equal full key multiplicity functions give identical
actual masked counts and centers. The site, filter, and even the epochs of
the two packets need not be equal. -/
lemma packet_eq_of_edges_eq (rate : Key → ℝ) (on : Key → Bool)
    {t s t' s' : ℕ} {E E' : Finset (ℕ × ℕ)}
    (he : M.edges t s E = M.edges t' s' E') :
    M.onCount t s E on = M.onCount t' s' E' on ∧
      M.packetCenter rate t s E = M.packetCenter rate t' s' E' := by
  classical
  let K₁ := E.image (fun e ↦ M.key t e.1) ∪ E'.image (fun e ↦ M.key t' e.1)
  let K₂ := E.image (fun e ↦ M.key s e.2) ∪ E'.image (fun e ↦ M.key s' e.2)
  have ha : ∀ e ∈ E, M.key t e.1 ∈ K₁ := fun e he ↦ mem_union_left _ (mem_image_of_mem _ he)
  have hb : ∀ e ∈ E, M.key s e.2 ∈ K₂ := fun e he ↦ mem_union_left _ (mem_image_of_mem _ he)
  have hc : ∀ e ∈ E', M.key t' e.1 ∈ K₁ := fun e he ↦ mem_union_right _ (mem_image_of_mem _ he)
  have hd : ∀ e ∈ E', M.key s' e.2 ∈ K₂ := fun e he ↦ mem_union_right _ (mem_image_of_mem _ he)
  constructor
  · rw [M.onCount_eq_sum_edges t s E K₁ K₂ on ha hb,
        M.onCount_eq_sum_edges t' s' E' K₁ K₂ on hc hd, he]
  · let F := fun (i j : Key) ↦ rate i * rate j
    change (∑ e ∈ E, F (M.key t e.1) (M.key s e.2)) = ∑ e ∈ E', F (M.key t' e.1) (M.key s' e.2)
    rw [← M.sum_edges_nsmul_eq t s E K₁ K₂ F ha hb,
        ← M.sum_edges_nsmul_eq t' s' E' K₁ K₂ F hc hd, he]

/-- In the actual horizon law, a centered near-deviation event with threshold
fixed across the stage; in particular its threshold does not vary with `n`.
Using `log n` in the per-target comparison comes *after* the entropy bound. -/
def packetDev (rate : Key → ℝ) (B t s : ℕ) (E : Finset (ℕ × ℕ)) (g : ℝ)
    (b : M.keyUniverse B → Bool) : Prop :=
  g ≤ |(M.onCount t s E (M.liftMask B b) : ℝ) - M.packetCenter rate t s E|

/-- One collection of near deviating packets, tested separately for each slice.
`V` is the site set *after horizon truncation*. Bounds on probability concern
only its members. `a` is a uniform bound on *each* slice's matrix count. -/
lemma prob_any_packet_le {σ : Type*} [Fintype σ] (rate : Key → ℝ) (B : ℕ)
    (hr : Bern.Valid (fun i : M.keyUniverse B ↦ rate i.val)) (V : Finset ℕ)
    (u v : σ → ℕ) (E : σ → ℕ → Finset (ℕ × ℕ)) (g p a : ℝ) (hp0 : 0 ≤ p)
    (card : ∀ z, ((V.image (fun n ↦ M.edges (u z) (v z) (E z n))).card : ℝ) ≤ a)
    (tail : ∀ z n, n ∈ V → Bern.prob (fun i : M.keyUniverse B ↦ rate i.val)
      (M.packetDev rate B (u z) (v z) (E z n) g) ≤ p) :
    Bern.prob (fun i : M.keyUniverse B ↦ rate i.val) (fun b ↦ ∃ z n, n ∈ V ∧
      M.packetDev rate B (u z) (v z) (E z n) g b) ≤ (Fintype.card σ : ℝ) * a * p := by
  classical
  let q := fun i : M.keyUniverse B ↦ rate i.val
  let P := fun (z : σ) n ↦ M.packetDev rate B (u z) (v z) (E z n) g
  have hz (z : σ) : Bern.prob q (fun b ↦ ∃ n ∈ V, P z n b) ≤ a*p := by
    apply (Bern.prob_exists_image_le hr V (fun n ↦ M.edges (u z) (v z) (E z n)) (P z) p
      ?_ (tail z)).trans (mul_le_mul_of_nonneg_right (card z) hp0)
    intro n _ n' _ he
    funext b
    have ⟨h1,h2⟩ := M.packet_eq_of_edges_eq rate (M.liftMask B b) he
    simp only [P, packetDev, h1, h2]
  calc _ ≤ ∑ z, Bern.prob q (fun b ↦ ∃ n ∈ V, P z n b) := Bern.prob_exists_le_sum hr _
       _ ≤ ∑ _z : σ, (a*p) := sum_le_sum fun z _ ↦ hz z
       _ = _ := by simp [nsmul_eq_mul,mul_assoc]

/-- Transfer a finite signature cardinal bound to the actual matrix image. -/
lemma card_image_le_image_of_feature {α τ γ : Type*} (S : Finset α) (sig : α → τ) (g : α → γ)
    (h : ∀ x ∈ S, ∀ y ∈ S, sig x = sig y → g x = g y) :
    (S.image g).card ≤ (S.image sig).card := by
  classical
  let T := S.image sig
  have hs (u : T) : ∃ x ∈ S, sig x = u.val := mem_image.mp u.prop
  choose r hrmem hr using hs
  have hg : ∀ i ∈ S.image g, ∃ u : T, g (r u) = i := by
    rintro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    let u : T := ⟨sig x, mem_image_of_mem _ hx⟩
    exact ⟨u, h _ (hrmem u) x hx (hr u)⟩
  calc _ ≤ (univ.image (fun u : T ↦ g (r u))).card := card_le_card (by
            intro i hi; obtain ⟨u,hu⟩ := hg i hi; exact mem_image.mpr ⟨u,mem_univ _,hu⟩)
       _ ≤ (univ : Finset (↥T)).card := card_image_le
       _ = _ := by simp [T]

/-- A whole stage of actually tested packets and uncompressed exceptional
sites. `J n` may include the per-site bad, tiny and middle-remote tests,
with different pointwise bounds `w n j` on their individual probabilities. -/
lemma prob_failStage_le_packet_tests {σ ι : Type*} [Fintype σ] (rate : Key → ℝ) (B t : ℕ)
    (hr : Bern.Valid (fun i : M.keyUniverse B ↦ rate i.val))
    (P : ℕ → ℕ → Prop) (u v : σ → ℕ) (E : σ → ℕ → Finset (ℕ × ℕ))
    (J : ℕ → Finset ι) (rawTest : ℕ → ι → (Key → Bool) → Prop) (w : ℕ → ι → ℝ)
    (g p a q : ℝ) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (ent : ∀ z, (((Ico (M.N t) (M.N (t+1))).image
      (fun n ↦ M.edges (u z) (v z) (E z n))).card : ℝ) ≤ a)
    (near : ∀ z n, n ∈ Ico (M.N t) (M.N (t+1)) → n ≤ B →
      Bern.prob (fun i : M.keyUniverse B ↦ rate i.val) (M.packetDev rate B (u z) (v z) (E z n) g) ≤ p)
    (raw : ∀ n ∈ Ico (M.N t) (M.N (t+1)), n ≤ B → ∀ j ∈ J n,
      Bern.prob (fun i : M.keyUniverse B ↦ rate i.val) (fun b ↦ rawTest n j (M.liftMask B b)) ≤ w n j)
    (cost : ∀ n ∈ Ico (M.N t) (M.N (t+1)), (∑ j ∈ J n, w n j) ≤ q)
    (covers : ∀ n ∈ Ico (M.N t) (M.N (t+1)), n ≤ B → ∀ b : M.keyUniverse B → Bool,
      ¬ P n (sumRep (M.selected (M.liftMask B b)) n) →
        (∃ z, M.packetDev rate B (u z) (v z) (E z n) g b) ∨ (∃ j ∈ J n, rawTest n j (M.liftMask B b))) :
    Bern.prob (fun i : M.keyUniverse B ↦ rate i.val) (fun b ↦ M.failStage B t P (M.liftMask B b)) ≤
      (Fintype.card σ : ℝ) * a * p + ((M.N (t+1) - M.N t : ℕ) : ℝ) * q := by
  classical
  let V := (Ico (M.N t) (M.N (t+1))).filter (· ≤ B)
  let nearF (b : M.keyUniverse B → Bool) := ∃ z n, n ∈ V ∧ M.packetDev rate B (u z) (v z) (E z n) g b
  let rareF (b : M.keyUniverse B → Bool) := ∃ n ∈ V, ∃ j ∈ J n, rawTest n j (M.liftMask B b)
  have h₁ := M.prob_any_packet_le rate B hr V u v E g p a hp0 (fun z ↦ le_trans (by
    exact_mod_cast Finset.card_le_card ((image_mono _) (filter_subset _ _))) (ent z))
    (fun z n hn ↦ near z n (mem_filter.mp hn).1 (mem_filter.mp hn).2)
  have h₂ (n) (hn : n ∈ V) : Bern.prob (fun i : M.keyUniverse B ↦ rate i.val)
      (fun b ↦ ∃ j ∈ J n, rawTest n j (M.liftMask B b)) ≤ q :=
    (Bern.prob_exists_mem_le_sum hr (J n) (fun j b ↦ rawTest n j (M.liftMask B b))).trans <|
      (sum_le_sum (raw n (mem_filter.mp hn).1 (mem_filter.mp hn).2)).trans (cost n (mem_filter.mp hn).1)
  have h₃ : Bern.prob (fun i : M.keyUniverse B ↦ rate i.val) rareF ≤ ((M.N (t+1) - M.N t : ℕ) : ℝ) * q := by
    calc _ ≤ ∑ n ∈ V, Bern.prob (fun i : M.keyUniverse B ↦ rate i.val)
             (fun b ↦ ∃ j ∈ J n, rawTest n j (M.liftMask B b)) := Bern.prob_exists_mem_le_sum hr V _
         _ ≤ ∑ _n ∈ V, q := sum_le_sum h₂
         _ = (V.card : ℝ) * q := by simp [nsmul_eq_mul]
         _ ≤ _ := mul_le_mul_of_nonneg_right (by
           exact_mod_cast (Finset.card_filter_le _ _).trans (Nat.card_Ico _ _).le) hq0
  calc _ ≤ Bern.prob (fun i : M.keyUniverse B ↦ rate i.val) (fun b ↦ nearF b ∨ rareF b) := Bern.prob_mono hr (by
            rintro b ⟨n,hB,h₁,h₂,hf⟩
            have hs := mem_Ico.mpr ⟨h₁,h₂⟩
            have hn : n ∈ V := mem_filter.mpr ⟨hs,hB⟩
            rcases covers n hs hB b hf with ⟨z,hz⟩ | hj
            · exact Or.inl ⟨z,n,hn,hz⟩
            · exact Or.inr ⟨n,hn,hj⟩)
       _ ≤ _ := (Bern.prob_or_le_add hr nearF rareF).trans (add_le_add h₁ h₃)

/-- The logarithmic principal term itself. A finite number of missing initial
stages (in particular stage 0) is immaterial. -/
theorem exists_one_of_packet_budget (hl : Monotone M.left) (rate : Key → ℝ)
    (hr : ∀ i, 0 ≤ rate i ∧ rate i ≤ 1) (tol budget : ℕ → ℝ)
    (htol : Tendsto tol atTop (𝓝 0)) (hb : Summable budget) (hb₀ : ∀ t, 0 ≤ budget t)
    (hstage : ∀ᶠ t in atTop, ∀ B, Bern.prob (fun i : M.keyUniverse B ↦ rate i.val)
      (fun b ↦ M.failStage B t (fun n r ↦ |(r : ℝ)-Real.log n| ≤ tol t * Real.log n) (M.liftMask B b)) ≤ budget t) :
    ∃ on : Key → Bool, Tendsto (fun n ↦ (sumRep (M.selected on) n : ℝ) / Real.log n) atTop (𝓝 1) := by
  refine M.selected_limit_of_stage_budget M.keyUniverse M.liftMask rate (fun B i ↦ hr i.val)
    (fun n ↦ Real.log n) 1 ?_ tol htol budget hb hb₀ ?_
  · exact tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast show 1 < n by omega)
      simp [hl.ne'])
  filter_upwards [hstage] with t ht
  intro B
  apply (Bern.prob_mono (fun i ↦ hr i.val) ?_).trans (ht B)
  rintro b ⟨n,hB,hlo,hhi,hd⟩
  refine ⟨n,hB,hlo,hhi,not_le.mpr ?_⟩
  simpa only [M.epoch_eq_of_mem hl hlo hhi] using hd

end Erdos66.Roll.Model
