import Submission.CountingBasics

/-! # Joining two extensions of a partial embedding -/

open Finset Function SimpleGraph
namespace Erdos548.Count

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]

def KernelOK (m : ℚ) (R C : V → ℚ) (J : V → V → ℚ) : Prop :=
  (∀ a b, 0 ≤ J a b) ∧ (∀ a, J a a = 0) ∧
  (∀ a b, (∑ z, J a z) + J a b ≤ R a) ∧ (∀ a b, (∑ z, J z b) + J a b ≤ C b) ∧
  (∑ a, R a) + (∑ b, C b) - m ≤ ∑ a, ∑ b, J a b

def CanCouple (V : Type*) [Fintype V] : Prop :=
  ∀ (m : ℚ) (_ : 0 ≤ m) (R C : V → ℚ), (∀ a, 0 ≤ R a) → (∀ b, 0 ≤ C b) →
  (∀ a, (∑ z, R z) + R a ≤ m) → (∀ b, (∑ z, C z) + C b ≤ m) → ∃ J, KernelOK m R C J

private noncomputable def kern (m : ℚ) (R C : V → ℚ) : V → V → ℚ := by
  classical
  exact if h : ∃ J, KernelOK m R C J then h.choose else 0

private theorem kern_spec {m : ℚ} {R C : V → ℚ} (h : ∃ J, KernelOK m R C J) :
    KernelOK m R C (kern m R C) := by
  classical
  simpa only [kern, dif_pos h] using h.choose_spec

private theorem upd_agree {s : Finset U} {x : U} {a : V} {f : U → V} (hx : x ∉ s) :
    ∀ i ∈ s, update f x a i = f i := by
  intro i hi
  exact update_of_ne (show i ≠ x by rintro rfl; exact hx hi) _ _

private theorem agree_upd {s : Finset U} {x : U} {a : V} {f g : U → V}
    (hfg : ∀ i ∈ s, f i = g i) : ∀ i ∈ insert x s, update f x a i = update g x a i := by
  intro i hi
  by_cases h : i = x
  · simp [h]
  · rw [update_of_ne h, update_of_ne h]; exact hfg _ ((mem_insert.mp hi).resolve_left h)

/-- Add two distinct, nonadjacent guest vertices. The local weight inequality gives a
supermodular inequality for the four total masses. -/
theorem cell (hK : CanCouple V) {T : SimpleGraph U} {G : SimpleGraph V} {s : Finset U}
    {w p q : Wt U V} {x y : U} (hx : x ∉ s) (hy : y ∉ s) (hne : x ≠ y) (hno : ¬ T.Adj x y)
    (hw : Good T G s w) (hp : Good T G (insert x s) p) (hq : Good T G (insert y s) q)
    (hr : ExtendsAt x w p) (hc : ExtendsAt y w q) :
    ∃ W : Wt U V, Good T G (insert x (insert y s)) W ∧ ExtendsAt y p W ∧ ExtendsAt x q W ∧
      mass (insert x s) p + mass (insert y s) q - mass s w ≤ mass (insert x (insert y s)) W := by
  classical
  let j := fun f : U → V ↦ kern (w f) (fun a ↦ p (update f x a)) (fun b ↦ q (update f y b))
  have J (f : U → V) : KernelOK (w f) (fun a ↦ p (update f x a))
      (fun b ↦ q (update f y b)) (j f) :=
    kern_spec <| hK _ (hw.nonneg f) _ _ (fun _ ↦ hp.nonneg _) (fun _ ↦ hq.nonneg _) (hr f) (hc f)
  have Jcon {f g : U → V} (e : ∀ i ∈ s, f i = g i) : j f = j g := by
    dsimp only [j]; rw [hw.dep f g e]
    congr 1
    · funext a; exact hp.dep _ _ (agree_upd e)
    · funext a; exact hq.dep _ _ (agree_upd e)
  have jcX (f : U → V) (a : V) : j (update f x a) = j f := Jcon (upd_agree hx)
  have jcY (f : U → V) (a : V) : j (update f y a) = j f := Jcon (upd_agree hy)
  let W := fun f : U → V ↦ j f (f x) (f y)
  have WX (f : U → V) (a : V) : W (update f x a) = j f a (f y) := by
    simp only [W,jcX,update_self,update_of_ne hne.symm]
  have WY (f : U → V) (a : V) : W (update f y a) = j f (f x) a := by
    simp only [W,jcY,update_self,update_of_ne hne]
  have eY : ExtendsAt y p W := by
    intro f v
    simpa only [marginal,WY,update_eq_self] using (J f).2.2.1 (f x) v
  have eX : ExtendsAt x q W := by
    intro f v
    simpa only [marginal,WX,update_eq_self] using (J f).2.2.2.1 v (f y)
  have goodW : Good T G (insert x (insert y s)) W := by
    have pp (f) (hf : 0 < W f) : 0 < p f := by
      have h := (J f).2.2.1 (f x) (f y); simp only [update_eq_self] at h
      exact lt_of_lt_of_le hf ((le_add_of_nonneg_left (sum_nonneg fun b _ ↦ (J f).1 (f x) b)).trans h)
    have qq (f) (hf : 0 < W f) : 0 < q f := by
      have h := (J f).2.2.2.1 (f x) (f y); simp only [update_eq_self] at h
      exact lt_of_lt_of_le hf ((le_add_of_nonneg_left (sum_nonneg fun a _ ↦ (J f).1 a (f y))).trans h)
    refine ⟨?_,fun f ↦ (J f).1 _ _,?_,?_⟩
    · intro f g he
      have ee : ∀ i ∈ s, f i = g i := fun i hi ↦ he i (by simp [hi])
      have ex := he x (by simp); have ey := he y (by simp)
      dsimp only [W]; rw [Jcon ee,ex,ey]
    · intro f hf a ha b hb e
      have ij1 := hp.inj f (pp f hf); have ij2 := hq.inj f (qq f hf)
      have e0 : f x ≠ f y := by
        intro e'; have z := (J f).2.1 (f y); change 0 < j f (f x) (f y) at hf; rw [e',z] at hf; linarith
      simp only [mem_coe,mem_insert] at ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
      · rfl
      · exact (e0 e).elim
      · exact ij1 (mem_insert_self ..) (mem_insert_of_mem hb) e
      · exact (e0 e.symm).elim
      · rfl
      · exact ij2 (mem_insert_self ..) (mem_insert_of_mem hb) e
      · exact ij1 (mem_insert_of_mem ha) (mem_insert_self ..) e
      · exact ij2 (mem_insert_of_mem ha) (mem_insert_self ..) e
      · exact ij1 (mem_insert_of_mem ha) (mem_insert_of_mem hb) e
    · intro f hf a ha b hb e
      have mp := hp.hom f (pp f hf); have mq := hq.hom f (qq f hf)
      simp only [mem_insert] at ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
      · exact (e.ne rfl).elim
      · exact (hno e).elim
      · exact mp _ (mem_insert_self ..) _ (mem_insert_of_mem hb) e
      · exact (hno e.symm).elim
      · exact (e.ne rfl).elim
      · exact mq _ (mem_insert_self ..) _ (mem_insert_of_mem hb) e
      · exact mp _ (mem_insert_of_mem ha) _ (mem_insert_self ..) e
      · exact mq _ (mem_insert_of_mem ha) _ (mem_insert_self ..) e
      · exact mp _ (mem_insert_of_mem ha) _ (mem_insert_of_mem hb) e
  refine ⟨W,goodW,eY,eX,?_⟩
  have bound (f : U → V) : marginal x p f + marginal y q f - w f ≤ marginal x (marginal y W) f := by
    simpa only [marginal,WY,jcX, update_self] using (J f).2.2.2.2
  rw [mass_insert hx, mass_insert hy,
    show insert x (insert y s) = insert y (insert x s) from Finset.insert_comm ..,
    mass_insert (show y ∉ insert x s by simp [hne.symm,hy]), mass_insert hx]
  simpa only [mass_sub, mass_add] using mass_mono (s := s) bound

end Erdos548.Count
