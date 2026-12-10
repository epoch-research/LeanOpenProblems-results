import Submission.Words
/-!
# Counting simple path words

For large minimum degree, each prefix admits at least half the degree scale in
fresh extensions. In the other direction, with a fixed segment at a fixed
position, remove one end at a time; every removal has fibers of size at most
the maximum degree.
-/
namespace TurEx.Bank
open Finset SimpleGraph
open scoped Classical

variable {W : Type} {k : ℕ} {G : SimpleGraph W}

private abbrev initPart (p : Word W (k+1)) : Word W k := fun i ↦ p i.castSucc
private abbrev tailPart (p : Word W (k+1)) : Word W k := fun i ↦ p i.succ
private abbrev firstV (p : Word W k) : W := p 0
private abbrev lastV (p : Word W k) : W := p (Fin.last k)

private theorem ok_init {p : Word W (k+1)} (hp : p.ok G) : (initPart p).ok G :=
  ⟨hp.1.comp (Fin.castSucc_injective _), fun i ↦ hp.2 i.castSucc⟩

private theorem ok_tail {p : Word W (k+1)} (hp : p.ok G) : (tailPart p).ok G :=
  ⟨hp.1.comp (Fin.succ_injective _), fun i ↦ hp.2 i.succ⟩

private theorem ok_snoc {p : Word W k} (hp : p.ok G) {v : W} (hv : v ∉ Set.range p)
    (ha : G.Adj (lastV p) v) : Word.ok (Fin.snoc p v : Word W (k+1)) G := by
  refine ⟨Fin.snoc_injective_iff.mpr ⟨hp.1,hv⟩, ?_⟩
  intro i
  refine Fin.lastCases ?_ (fun t ↦ ?_) i
  · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] using ha
  · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hp.2 t

/-- Sum the uniform fiber bound over an allowed set of images. -/
theorem fibers_le {α β : Type} [DecidableEq β] {S : Finset α} {T : Finset β}
    (f : α → β) (hf : ∀ a ∈ S, f a ∈ T) {c : ℕ}
    (hc : ∀ b ∈ T, (S.filter (fun a ↦ f a = b)).card ≤ c) : S.card ≤ T.card * c := by
  calc S.card = ∑ b ∈ T, (S.filter (fun a ↦ f a = b)).card := card_eq_sum_card_fiberwise hf
       _ ≤ ∑ _ ∈ T, c := sum_le_sum hc
       _ = _ := by simp

variable [Fintype W]

/-- All simple oriented words of length `k`. -/
noncomputable def paths (G : SimpleGraph W) (k : ℕ) : Finset (Word W k) :=
  univ.filter (fun p ↦ p.ok G)

@[simp] theorem mem_paths {p : Word W k} : p ∈ paths G k ↔ p.ok G := by simp [paths]

variable [DecidableRel G.Adj]

private theorem fresh_extensions {p : Word W k} (hp : p.ok G) {d : ℕ}
    (hmin : d ≤ G.degree (lastV p)) (hd : 2*(k+1) ≤ d) :
    d ≤ 2 * ((paths G (k+1)).filter (fun q ↦ initPart q = p)).card := by
  classical
  let used := (univ : Finset (Fin (k+1))).image p
  let fresh := G.neighborFinset (lastV p) \ used
  have hused : used.card ≤ k+1 := by simpa [used] using (card_image_le (s := univ) (f := p))
  have hcost : d ≤ fresh.card + used.card :=
    hmin.trans ((G.card_neighborFinset_eq_degree _).ge.trans card_le_card_sdiff_add_card)
  have hcnt : fresh.card ≤ ((paths G (k+1)).filter (fun q ↦ initPart q = p)).card := by
    apply card_le_card_of_injOn (fun v ↦ (Fin.snoc p v : Word W (k+1)))
    · intro v hv
      obtain ⟨hadj, hnot⟩ := mem_sdiff.mp hv
      refine mem_filter.mpr ⟨mem_paths.mpr (ok_snoc hp ?_ ((G.mem_neighborFinset ..).mp hadj)), ?_⟩
      · rintro ⟨i,rfl⟩; exact hnot (mem_image_of_mem _ (mem_univ i))
      · exact Fin.init_snoc ..
    · intro v _ w _ he
      simpa only [Fin.snoc_last] using congrFun he (Fin.last (k+1))
  omega

/-- At least `|W|*(d/2)^k` paths, with the denominators cleared. -/
theorem paths_many {d : ℕ} (hmin : ∀ v, d ≤ G.degree v) (k : ℕ) (hd : 2*k ≤ d) :
    Fintype.card W * d^k ≤ 2^k * (paths G k).card := by
  classical
  induction k with
  | zero =>
    simp only [pow_zero, mul_one, one_mul]
    change (univ : Finset W).card ≤ _
    apply card_le_card_of_injOn (fun v ↦ (fun _ ↦ v : Word W 0))
    · intro v _; exact mem_paths.mpr ⟨fun a b _ ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega), Fin.elim0⟩
    · intro v _ w _ h; exact congrFun h 0
  | succ n ih =>
    have hstep : (paths G n).card * d ≤ 2*(paths G (n+1)).card := calc
      _ = ∑ _ ∈ paths G n, d := by simp
      _ ≤ ∑ p ∈ paths G n, 2*((paths G (n+1)).filter (fun q ↦ initPart q = p)).card :=
        sum_le_sum fun p hp ↦ fresh_extensions (mem_paths.mp hp) (hmin _) hd
      _ = _ := by
        rw [← mul_sum]
        congr 1
        exact (card_eq_sum_card_fiberwise (f := initPart) (s := paths G (n+1)) (t := paths G n)
          (fun _ hp ↦ mem_paths.mpr (ok_init (mem_paths.mp hp)))).symm
    calc Fintype.card W * d^(n+1) = (Fintype.card W * d^n)*d := by rw [pow_succ, mul_assoc]
         _ ≤ (2^n * (paths G n).card)*d := Nat.mul_le_mul_right _ (ih (by omega))
         _ ≤ 2^n * (2*(paths G (n+1)).card) := by rw [mul_assoc]; gcongr
         _ = _ := by rw [pow_succ, mul_assoc]

private theorem count_by_init {Δ : ℕ} (hmax : ∀ v, G.degree v ≤ Δ)
    (S : Finset (Word W (k+1))) (hok : ∀ p ∈ S, p.ok G) :
    S.card ≤ (S.image initPart).card * Δ := by
  classical
  apply fibers_le initPart (fun _ hp ↦ mem_image_of_mem _ hp)
  intro q _
  calc _ ≤ (G.neighborFinset (lastV q)).card := by
         apply card_le_card_of_injOn lastV
         · intro p hp
           obtain ⟨hS, he⟩ := mem_filter.mp hp
           apply (G.mem_neighborFinset ..).mpr
           rw [← he]
           exact (hok p hS).2 (Fin.last k)
         · intro p hp r hr he
           have hpr := (mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm
           funext i; exact Fin.lastCases he (congrFun hpr) i
       _ ≤ _ := (G.card_neighborFinset_eq_degree _).le.trans (hmax _)

private theorem count_by_tail {Δ : ℕ} (hmax : ∀ v, G.degree v ≤ Δ)
    (S : Finset (Word W (k+1))) (hok : ∀ p ∈ S, p.ok G) :
    S.card ≤ (S.image tailPart).card * Δ := by
  classical
  apply fibers_le tailPart (fun _ hp ↦ mem_image_of_mem _ hp)
  intro q _
  calc _ ≤ (G.neighborFinset (firstV q)).card := by
         apply card_le_card_of_injOn firstV
         · intro p hp
           obtain ⟨hS, he⟩ := mem_filter.mp hp
           apply (G.mem_neighborFinset ..).mpr
           rw [← he]
           exact ((hok p hS).2 0).symm
         · intro p hp r hr he
           have hpr := (mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm
           funext i; exact Fin.cases he (congrFun hpr) i
       _ ≤ _ := (G.card_neighborFinset_eq_degree _).le.trans (hmax _)

omit [Fintype W] in
private theorem count_whole {i Δ : ℕ} (hi : i+k ≤ k) (q : Word W k)
    (S : Finset (Word W k)) (he : ∀ p ∈ S, seg p i k hi = q) : S.card ≤ Δ^(k-k) := by
  obtain rfl : i = 0 := by omega
  simp only [Nat.sub_self, pow_zero]; apply card_le_one.mpr
  intro p hp r hr
  funext t
  simpa [seg] using congrFun ((he p hp).trans (he r hr).symm) t

/-- For any prescribed word at a prescribed position, there are at most
`Δ^(k-j)` extensions, even allowing additions on both sides. -/
theorem extension_count {Δ : ℕ} (hmax : ∀ v, G.degree v ≤ Δ) {j : ℕ} (q : Word W j) :
    ∀ k i (hi : i+j ≤ k) (S : Finset (Word W k)),
      (∀ p ∈ S, p.ok G) → (∀ p ∈ S, seg p i j hi = q) → S.card ≤ Δ^(k-j) := by
  classical
  intro k
  induction k with
  | zero =>
    intro i hi S _ he
    obtain rfl : j = 0 := by omega
    exact count_whole hi q S he
  | succ k ih =>
    intro i hi S hok he
    by_cases h : j = k+1
    · subst j; exact count_whole hi q S he
    have hj : j ≤ k := by omega
    rw [show k+1-j = (k-j)+1 by omega, pow_succ]
    by_cases hi' : i+j ≤ k
    · apply (count_by_init hmax S hok).trans
      apply Nat.mul_le_mul_right
      apply ih i hi'
      · intro u hu; obtain ⟨p,hp,rfl⟩ := mem_image.mp hu; exact ok_init (hok p hp)
      · intro u hu; obtain ⟨p,hp,rfl⟩ := mem_image.mp hu; exact he p hp
    · obtain ⟨r,rfl⟩ : ∃ r, i = r+1 := ⟨i-1,by omega⟩
      have hr : r+j ≤ k := by omega
      apply (count_by_tail hmax S hok).trans
      apply Nat.mul_le_mul_right
      apply ih r hr
      · intro u hu; obtain ⟨p,hp,rfl⟩ := mem_image.mp hu; exact ok_tail (hok p hp)
      · intro u hu; obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
        rw [← he p hp]
        funext t; change p _ = p _; apply congrArg p; apply Fin.ext; dsimp; omega

end TurEx.Bank
