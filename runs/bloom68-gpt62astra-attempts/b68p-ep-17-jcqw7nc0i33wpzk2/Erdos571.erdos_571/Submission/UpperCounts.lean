import Submission.UpperPath

namespace E571.UpperProof
open Finset
variable {W : Type*} [Fintype W] {m j a D d : ℕ} {G : SimpleGraph W} [DecidableRel G.Adj]
variable {P : Finset (Tuple W m)}

def init (p : Tuple W (m+1)) : Tuple W m := fun i => p i.castSucc

theorem init_last_inj {p q : Tuple W (m+1)} (h : init p = init q) (e : last p = last q) : p = q := by
  funext i; exact Fin.lastCases e (congrFun h) i

theorem adj_next {p : Tuple W (m+1)} (hp : Steps G p) : G.Adj (last (init p)) (last p) := hp (Fin.last m)

theorem init_steps {p : Tuple W (m+1)} (hp : Steps G p) : Steps G (init p) := fun i => hp i.castSucc

noncomputable def img {α β : Type*} (s : Finset α) (f : α → β) : Finset β := by classical exact s.image f
@[simp] theorem mem_img {α β : Type*} {s : Finset α} {f : α → β} {y : β} :
    y ∈ img s f ↔ ∃ x ∈ s, f x = y := by classical simp [img]

theorem init_factor (hd : ∀ v, G.degree v ≤ D) (S : Finset (Tuple W (m+1)))
    (hs : ∀ p ∈ S, Steps G p) : S.card ≤ (img S init).card * D := by
  classical
  apply count_fibers (f := init) (fun p hp => mem_img.mpr ⟨_,hp,rfl⟩)
  intro q _
  calc (S.filter (fun p => init p = q)).card ≤ (G.neighborFinset (last q)).card := by
         apply count_maps (f := last)
         · intro p hp; obtain ⟨hp,rfl⟩ := mem_filter.mp hp
           exact (G.mem_neighborFinset _ _).mpr (adj_next (hs _ (mem_filter.mp hp).1))
         · intro p hp p' hp' hh
           exact init_last_inj ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm) hh
       _ ≤ D := hd _

theorem prefix_factor (hd : ∀ v, G.degree v ≤ D) (S : Finset (Tuple W m))
    (hs : ∀ p ∈ S, Steps G p) (a : ℕ) (ha : a ≤ m) :
    S.card ≤ (img S (fun p => slice p 0 a (by omega))).card * D^(m-a) := by
  classical
  induction m generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    subst a; simp [img]
  | succ m ih =>
    rcases ha.eq_or_lt with rfl | hlt
    · simp [img]
    have ham : a ≤ m := by omega
    have hr := ih (img S init) (by rintro q hq; obtain ⟨p,hp,rfl⟩ := mem_img.mp hq; exact init_steps (hs _ hp)) a ham
    have hi : img (img S init) (fun p => slice p 0 a (by omega)) = img S (fun p => slice p 0 a (by omega)) := by
      ext q; simp only [mem_img]; constructor
      · rintro ⟨_, ⟨p,hp,rfl⟩, rfl⟩; exact ⟨p,hp,rfl⟩
      · rintro ⟨p,hp,rfl⟩; exact ⟨_,⟨_,hp,rfl⟩,rfl⟩
    rw [hi] at hr
    calc S.card ≤ _ := init_factor hd S hs
         _ ≤ _ := Nat.mul_le_mul_right D hr
         _ = _ := by rw [show m+1-a = m-a+1 by omega, pow_succ, Nat.mul_assoc]

theorem suffix_factor (hd : ∀ v, G.degree v ≤ D) (S : Finset (Tuple W m))
    (hs : ∀ p ∈ S, Steps G p) (a j : ℕ) (h : a+j = m) :
    S.card ≤ (img S (fun p => slice p a j h.le)).card * D^a := by
  classical
  let R := img S reverse
  have hR : ∀ q ∈ R, Steps G q := by rintro q hq; obtain ⟨p,hp,rfl⟩ := mem_img.mp hq; exact (hs _ hp).reverse
  have hc : R.card = S.card := by classical simp [R, img, card_image_of_injective _ (Function.LeftInverse.injective reverse_reverse)]
  have hsli (p : Tuple W m) : slice (reverse p) 0 j (by omega) = reverse (slice p a j h.le) := by
    funext i; apply congrArg p; apply Fin.ext
    simp [Fin.rev]; omega
  have he : img R (fun q => slice q 0 j (by omega)) = img (img S (fun p => slice p a j h.le)) reverse := by
    ext q; simp only [R,mem_img]; constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩; exact ⟨_,⟨_,hp,rfl⟩,(hsli p).symm⟩
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩; exact ⟨_,⟨_,hp,rfl⟩,hsli p⟩
  have hh := prefix_factor hd R hR j (by omega)
  rw [hc, he, show m-j=a by omega] at hh
  simpa [img, card_image_of_injective _ (Function.LeftInverse.injective reverse_reverse)] using hh

theorem slice_factor (hd : ∀ v, G.degree v ≤ D) (S : Finset (Tuple W m)) (hs : ∀ p ∈ S, Steps G p)
    (a j : ℕ) (h : a+j ≤ m) : S.card ≤ (img S (fun p => slice p a j h)).card * D^(m-j) := by
  classical
  let R := img S (fun p => slice p 0 (a+j) (by omega))
  have hp : S.card ≤ R.card * D^(m-(a+j)) := prefix_factor hd S hs _ h
  have hsuf := suffix_factor hd R (by rintro q hq; obtain ⟨p,hp,rfl⟩ := mem_img.mp hq; exact (hs p hp).slice _ _ _) a j rfl
  have he : img R (fun q => slice q a j (by omega)) = img S (fun p => slice p a j h) := by
    ext q; simp only [R,mem_img]; constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩; exact ⟨p,hp,by simp [slice]; funext i; apply congrArg p; apply Fin.ext; simp⟩
    · rintro ⟨p,hp,rfl⟩; exact ⟨_,⟨p,hp,rfl⟩,by simp [slice]; funext i; apply congrArg p; apply Fin.ext; simp⟩
  rw [he] at hsuf
  exact hp.trans ((Nat.mul_le_mul_right _ hsuf).trans_eq (by rw [Nat.mul_assoc, ← pow_add]; congr 2; omega))

theorem start_count (hd : ∀ v, G.degree v ≤ D) (S : Finset (Tuple W m)) (hs : ∀ p ∈ S, Steps G p)
    (x : W) (hx : ∀ p ∈ S, first p = x) : S.card ≤ D^m := by
  classical
  have h := prefix_factor hd S hs 0 (by omega)
  have hi : (img S (fun p => slice p 0 0 (by omega))).card ≤ 1 := by
    apply Finset.card_le_one.mpr; intro u hu v hv
    obtain ⟨p,hp,rfl⟩ := mem_img.mp hu; obtain ⟨q,hq,rfl⟩ := mem_img.mp hv
    funext i; have he : i = 0 := Fin.ext (by omega); subst i; exact (hx _ hp).trans (hx _ hq).symm
  simpa using h.trans (Nat.mul_le_mul_right _ hi)

theorem ends_count (hd : ∀ v, G.degree v ≤ D) (S : Finset (Tuple W (m+1))) (hs : ∀ p ∈ S, Steps G p)
    (x y : W) (hx : ∀ p ∈ S, first p = x) (hy : ∀ p ∈ S, last p = y) : S.card ≤ D^m := by
  classical
  calc S.card ≤ (img S init).card := by
         apply count_maps (f := init) (fun p hp => mem_img.mpr ⟨_,hp,rfl⟩)
         intro p hp q hq e; exact init_last_inj e ((hy _ hp).trans (hy _ hq).symm)
       _ ≤ _ := start_count hd _ (by rintro _ h; obtain ⟨p,hp,rfl⟩ := mem_img.mp h; exact init_steps (hs _ hp)) x
         (by rintro _ h; obtain ⟨p,hp,rfl⟩ := mem_img.mp h; exact hx _ hp)

theorem position_count (hd : ∀ v, G.degree v ≤ D) (S : Finset (Tuple W m)) (hs : ∀ p ∈ S, Steps G p)
    (x y : W) (hx : ∀ p ∈ S, first p = x) (i : Fin m) (hy : ∀ p ∈ S, p i.succ = y) :
    S.card ≤ D^(m-1) := by
  classical
  let R := img S (fun p => slice p 0 (i.val+1) (by omega))
  have hp : S.card ≤ R.card * D^(m-(i.val+1)) := prefix_factor hd S hs _ (by omega)
  have hr : R.card ≤ D^i.val := ends_count hd R
    (by rintro _ h; obtain ⟨p,hp,rfl⟩ := mem_img.mp h; exact (hs _ hp).slice _ _ _) x y
    (by rintro _ h; obtain ⟨p,hp,rfl⟩ := mem_img.mp h; exact hx _ hp)
    (by rintro _ h; obtain ⟨p,hp,rfl⟩ := mem_img.mp h; convert hy _ hp using 1; apply congrArg p; apply Fin.ext; simp [slice,last])
  exact hp.trans ((Nat.mul_le_mul_right _ hr).trans_eq (by rw [←pow_add]; congr 1; omega))

theorem hit_count (hd : ∀ v, G.degree v ≤ D) (S : Finset (Tuple W m)) (hs : ∀ p ∈ S, Steps G p)
    (x : W) (hx : ∀ p ∈ S, first p = x) (T : Finset W) (hh : ∀ p ∈ S, ∃ i : Fin m, p i.succ ∈ T) :
    S.card ≤ (m * T.card) * D^(m-1) := by
  classical
  have hc := count_cover (s := S) (idx := (univ : Finset (Fin m)) ×ˢ T)
    (fun (v : Fin m × W) => S.filter (fun p => p v.1.succ = v.2)) (M := D^(m-1))
  simpa using hc (by
    intro p hp; obtain ⟨i,hi⟩ := hh _ hp
    exact ⟨(i,p i.succ),mem_product.mpr ⟨mem_univ _,hi⟩,mem_filter.mpr ⟨hp,rfl⟩⟩)
    (by intro v _; exact position_count hd _ (fun p hp => hs _ (mem_filter.mp hp).1) x v.2
          (fun p hp => hx _ (mem_filter.mp hp).1) v.1 (fun p hp => (mem_filter.mp hp).2))

end E571.UpperProof
