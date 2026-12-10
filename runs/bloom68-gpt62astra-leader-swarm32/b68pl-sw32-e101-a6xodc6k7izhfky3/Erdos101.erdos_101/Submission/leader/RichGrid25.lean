import FormalConjecturesUtil

/-! Rich affine functions on finite ordered real grids. -/
open Finset

namespace RichGrid25

noncomputable section

private def idx (A : Finset ℝ) (x : ℝ) : ℕ := (A.filter (· < x)).card

private lemma idx_le {A : Finset ℝ} (x : ℝ) : idx A x ≤ A.card := card_le_card (filter_subset _ _)

private lemma idx_mono (A : Finset ℝ) : Monotone (idx A) := by
  intro x y h
  exact card_le_card fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_of_lt_of_le (mem_filter.mp hz).2 h⟩

private lemma idx_strict {A : Finset ℝ} : StrictMonoOn (idx A) ↑A := by
  intro x hx y hy hxy
  apply card_lt_card
  have hs : A.filter (· < x) ⊆ A.filter (· < y) := fun z hz =>
    mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_trans (mem_filter.mp hz).2 hxy⟩
  rw [ssubset_iff_of_subset hs]
  exact ⟨x, mem_filter.mpr ⟨hx, hxy⟩, by simp⟩

def val (f : ℝ × ℝ) (x : ℝ) := f.1 * x + f.2

def hits (A B : Finset ℝ) (f : ℝ × ℝ) := A.filter (fun x => val f x ∈ B)

private def sig (A B : Finset ℝ) (M : ℕ) (f : ℝ × ℝ) (x : ℝ) :=
  idx A x / M + idx B (val f x) / M

private def neigh (A B : Finset ℝ) (M : ℕ) (f : ℝ × ℝ) (x : ℝ) : Prop :=
  ∃ z ∈ hits A B f, x ≠ z ∧ sig A B M f x = sig A B M f z

private noncomputable def good (A B : Finset ℝ) (M : ℕ) (f : ℝ × ℝ) : Finset ℝ :=
  by classical exact (hits A B f).filter (@neigh A B M f)

private lemma sig_pair {A B : Finset ℝ} {M : ℕ} {f : ℝ × ℝ} (hf : 0 ≤ f.1) {x z : ℝ}
    (h : sig A B M f x = sig A B M f z) :
    idx A x / M = idx A z / M ∧ idx B (val f x) / M = idx B (val f z) / M := by
  have mono₁ : Monotone fun x => idx A x / M := fun _ _ h => Nat.div_le_div_right (idx_mono A h)
  have mono₂ : Monotone fun x => idx B (val f x) / M := fun _ _ h => Nat.div_le_div_right <|
    idx_mono B <| add_le_add_left (mul_le_mul_of_nonneg_left h hf) _
  unfold sig at h
  rcases le_total x z with h'|h'
  · specialize mono₁ h'; specialize mono₂ h'; dsimp only at mono₁ mono₂; omega
  · specialize mono₁ h'; specialize mono₂ h'; dsimp only at mono₁ mono₂; omega

private lemma many_good {K n : ℕ} (_hK : 0 < K) (hn : 4*K ≤ n) {A B : Finset ℝ}
    (hA : A.card ≤ n) (hB : B.card ≤ n) {f : ℝ × ℝ} (h : n ≤ K * (hits A B f).card) :
    n ≤ 2*K*(good A B (8*K) f).card := by
  classical
  let M := 8*K
  let U := hits A B f
  let bad := U.filter fun x => ¬neigh A B M f x
  have hinj : Set.InjOn (sig A B M f) ↑bad := by
    intro x hx z hz heq
    by_contra hne
    exact (mem_filter.mp hx).2 ⟨z, (mem_filter.mp hz).1, hne, heq⟩
  have hsize : bad.card ≤ 2*(n/M)+1 := by
    have := card_le_card_of_injOn (t := range (2*(n/M)+1)) _ (fun x hx => by
      have h1 := @Nat.div_le_div_right (idx A x) n M ((idx_le x).trans hA)
      have h2 := @Nat.div_le_div_right (idx B (val f x)) n M ((idx_le _).trans hB)
      simpa only [sig, mem_coe, mem_range] using (by omega : idx A x / M + idx B (val f x) / M < 2 * (n/M)+1)) hinj
    rwa [card_range] at this
  have hadd : (good A B M f).card + bad.card = U.card := card_filter_add_card_filter_not _
  have hd := Nat.mul_div_le n M
  change 8*K*(n/M) ≤ n at hd
  have hb' := Nat.mul_le_mul_left (2*K) hsize
  have h' := Nat.mul_le_mul_left 4 h
  change n ≤ 2*K*(good A B M f).card
  change n ≤ K*U.card at h
  have : 2*K * bad.card ≤ n := by nlinarith
  nlinarith [Nat.mul_le_mul_left K (show U.card ≤ (good A B M f).card + bad.card from hadd.ge)]

private noncomputable def other (A B : Finset ℝ) (M : ℕ) (f : ℝ × ℝ) (x : ℝ) :=
  by classical exact if h : neigh A B M f x then Classical.choose h else x

private lemma other_spec {A B : Finset ℝ} {M : ℕ} {f : ℝ × ℝ} {x : ℝ} (hx : x ∈ good A B M f) :
    other A B M f x ∈ hits A B f ∧ x ≠ other A B M f x ∧
    sig A B M f x = sig A B M f (other A B M f x) := by
  classical
  have h := (mem_filter.mp hx).2
  simpa only [other, dif_pos h] using (Classical.choose_spec h)

/-- Linear bound for distinct positive-slope (or constant) affine maps with at
least `n/K` matches in a finite real grid. -/
theorem rich_pos_bound {K n : ℕ} (hK : 0 < K) (hn : 4*K ≤ n) {A B : Finset ℝ}
    (hA : A.card ≤ n) (hB : B.card ≤ n) (F : Finset (ℝ × ℝ))
    (hF : ∀ f ∈ F, 0 ≤ f.1 ∧ n ≤ K * (hits A B f).card) :
    F.card ≤ (2*K)*(8*K)^2*n := by
  classical
  let M := 8*K
  have hM : 0 < M := by dsimp [M]; positivity
  let W := F.sigma (good A B M)
  let code (w : Σ _ : ℝ × ℝ, ℝ) : ℝ × ℝ × ℕ × ℕ :=
    let z := other A B M w.1 w.2
    (w.2, val w.1 w.2, idx A z % M, idx B (val w.1 z) % M)
  let T := A ×ˢ (B ×ˢ (range M ×ˢ range M))
  have hcount : W.card ≤ T.card := by
    apply card_le_card_of_injOn code
    · rintro ⟨f,x⟩ h
      have hx := (mem_filter.mp (mem_sigma.mp h).2).1
      exact mem_product.mpr ⟨(mem_filter.mp hx).1, mem_product.mpr ⟨(mem_filter.mp hx).2,
        mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hM), mem_range.mpr (Nat.mod_lt _ hM)⟩⟩⟩
    · rintro ⟨f,x⟩ hx ⟨g,y⟩ hy heq
      obtain ⟨hfg₁,hfg₂⟩ := mem_sigma.mp hx
      obtain ⟨hgh₁,hgh₂⟩ := mem_sigma.mp hy
      change (x, val f x, _, _) = (y, val g y, _, _) at heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl,hval,hmodx,hmody⟩ := heq
      let z := other A B M f x
      let z' := other A B M g x
      have ⟨hz,hne,hσ⟩ := other_spec hfg₂
      have ⟨hz',_,hσ'⟩ := other_spec hgh₂
      have hpp := sig_pair (hF f hfg₁).1 hσ
      have hqq := sig_pair (hF g hgh₁).1 hσ'
      have hdivx : idx A z/M = idx A z'/M := hpp.1.symm.trans hqq.1
      have hdivy : idx B (val f z)/M = idx B (val g z')/M := hpp.2.symm.trans (hval ▸ hqq.2)
      have hxeq : z = z' := by
        apply idx_strict.injOn (mem_filter.mp hz).1 (mem_filter.mp hz').1
        change idx A z % M = idx A z' % M at hmodx
        calc
          _ = M*(idx A z/M) + idx A z % M := (Nat.div_add_mod _ _).symm
          _ = _ := by rw [hdivx,hmodx,Nat.div_add_mod]
      have hyeq : val f z = val g z' := by
        apply idx_strict.injOn (mem_filter.mp hz).2 (mem_filter.mp hz').2
        change idx B (val f z) % M = idx B (val g z') % M at hmody
        calc
          _ = M*(idx B (val f z)/M) + idx B (val f z) % M := (Nat.div_add_mod _ _).symm
          _ = _ := by rw [hdivy,hmody,Nat.div_add_mod]
      have hf_eq_g : f = g := by
        rw [← hxeq] at hyeq
        have hz_ne : x ≠ z := hne
        have h1 : f.1 = g.1 := by
          have e : (f.1-g.1)*(x-z) = 0 := by unfold val at *; nlinarith
          rcases mul_eq_zero.mp e with e|e
          · linarith
          · exact (hz_ne (sub_eq_zero.mp e)).elim
        apply Prod.ext h1
        simpa [val, h1] using hval
      cases hf_eq_g
      rfl
  have htot : F.card * n ≤ (2*K)*W.card := by
    rw [show W.card = ∑ f ∈ F, (good A B M f).card by exact card_sigma _ _, mul_sum]
    simpa [M] using
      (sum_le_sum (s:=F) fun f hf => many_good hK hn hA hB (hF f hf).2)
  apply Nat.le_of_mul_le_mul_right (c := n) _ (by omega)
  calc
    _ ≤ _ := htot
    _ ≤ 2*K*T.card := Nat.mul_le_mul_left _ hcount
    _ = 2*K*(A.card*(B.card*(M*M))) := by simp [T]
    _ ≤ 2*K*(n*(n*(M*M))) := by gcongr
    _ = _ := by dsimp [M]; ring

/-- Arbitrary slopes. For fixed `K`, the number of `n/K`-rich affine maps is `O(n)`. -/
theorem rich_bound {K n : ℕ} (hK : 0 < K) (hn : 4*K ≤ n) {A B : Finset ℝ}
    (hA : A.card ≤ n) (hB : B.card ≤ n) (F : Finset (ℝ × ℝ))
    (hF : ∀ f ∈ F, n ≤ K * (hits A B f).card) :
    F.card ≤ 2*((2*K)*(8*K)^2)*n := by
  classical
  let Q := F.filter fun f => 0 ≤ f.1
  let R := F.filter fun f => ¬ 0 ≤ f.1
  have hc₁ := rich_pos_bound hK hn hA hB Q fun q hq => ⟨(mem_filter.mp hq).2, hF q (mem_filter.mp hq).1⟩
  let flip (f : ℝ × ℝ) := (-f.1,-f.2)
  have hf : Function.Injective flip := by
    intro a b h
    dsimp [flip] at h
    exact Prod.ext (neg_inj.mp <| congrArg Prod.fst h) (neg_inj.mp <| congrArg Prod.snd h)
  let B' := B.image Neg.neg
  have hcB' : B'.card ≤ n := card_image_le.trans hB
  have hv (f : ℝ × ℝ) : hits A B' (flip f) = hits A B f := by
    ext x
    have hv' : val (flip f) x = -val f x := by dsimp [val, flip]; ring
    simp only [hits, mem_filter, hv']
    constructor
    · rintro ⟨hx,h⟩
      obtain ⟨b,hb,he⟩ := mem_image.mp h
      exact ⟨hx, neg_inj.mp he ▸ hb⟩
    · rintro ⟨hx,h⟩
      exact ⟨hx,mem_image.mpr ⟨val f x, h, rfl⟩⟩
  have hc₂ := rich_pos_bound hK hn hA hcB' (R.image flip) (by
    intro g hg
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hg
    rw [hv]
    exact ⟨neg_nonneg.mpr (not_le.mp (mem_filter.mp hr).2).le, hF r (mem_filter.mp hr).1⟩)
  rw [card_image_of_injective _ hf] at hc₂
  have hs : Q.card + R.card = F.card := card_filter_add_card_filter_not _
  rw [mul_assoc 2, ← hs]
  omega

end
end RichGrid25
