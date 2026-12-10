import Submission.SceneComb4
import Submission.SceneBase4

/-! Elementary geometry for a bipartite graph of tagged directions in space. -/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Scene4

theorem Cap.mono {W : Type*} [AddCommGroup W] [Module ℝ W] {S T : Finset W}
    (hS : Cap S) (hTS : T ⊆ S) : Cap T := fun p v ↦
  (card_le_card (filter_subset_filter _ hTS)).trans (hS p v)

def sec (d e : P) : ST4.Ln := let a := (e.2-d.2)/(e.1-d.1); (a, d.2-d.1*a)

lemma on_sec_left (d e : P) : ST4.onLine (sec d e) d := by unfold sec ST4.onLine ST4.eval; ring
lemma on_sec_right {d e : P} (h : e.1 ≠ d.1) : ST4.onLine (sec d e) e := by
  unfold sec ST4.onLine ST4.eval
  field_simp [sub_ne_zero.mpr h]; ring
lemma on_affcomb {l : ST4.Ln} {d e : P} (hd : ST4.onLine l d) (he : ST4.onLine l e) (t : ℝ) :
    ST4.onLine l (d + t • (e-d)) := by
  change d.2 + t*(e.2-d.2) = (d.1+t*(e.1-d.1))*l.1+l.2
  change d.2 = d.1*l.1 + l.2 at hd; change e.2=e.1*l.1+l.2 at he
  rw [hd,he]; ring
lemma sec_of_on {l : ST4.Ln} {d e : P} (hd : ST4.onLine l d) (he : ST4.onLine l e) (h : e.1 ≠ d.1) : sec d e = l := by
  change d.2 = d.1*l.1 + l.2 at hd; change e.2=e.1*l.1+l.2 at he
  have h₁ : (e.2-d.2)/(e.1-d.1) = l.1 := by
    rw [div_eq_iff (sub_ne_zero.mpr h), hd,he]; ring
  apply Prod.ext h₁
  change d.2 - d.1*((e.2-d.2)/(e.1-d.1))=l.2
  rw [h₁,hd]; ring
lemma cap_onLine {B : Finset P} (hB : Cap B) (l : ST4.Ln) : (B.filter (ST4.onLine l)).card ≤ 4 := by
  apply le_trans (card_le_card ?_) (hB (0,l.2) (1,l.1))
  intro d hd
  obtain ⟨h,hh⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨h,d.1,Prod.ext (by simp) (by simpa [ST4.onLine,ST4.eval,add_comm] using hh)⟩

def shifts (u : P) (d e : P) : P := ((e.1-u.1)/(e.1-d.1)) • (d-u)

lemma dir_spec {x y : V} (h : x.2 ≠ y.2) : (x.2-y.2) • dir x y = x.1-y.1 := by
  simp [dir,smul_smul,sub_ne_zero.mpr h]
lemma pr_spec {x y : V} (h : x.2 ≠ y.2) (u : P) :
    pr u x = pr u y + (x.2-y.2) • (dir x y-u) := by
  rw [smul_sub,dir_spec h]; unfold pr; module
lemma pr_eq {x y : V} (h : x.2 ≠ y.2) : pr (dir x y) x = pr (dir x y) y := by simp [pr_spec h (dir x y)]
lemma pr_fiber {X : Finset V} (hX : Cap X) (u p : P) : (fiber X (pr u) p).card ≤ 4 := by
  apply le_trans (card_le_card ?_) (hX (p,0) (u,1))
  intro x hx
  simp only [fiber,mem_filter] at hx
  obtain ⟨h,hh⟩ := hx
  rw [pr,sub_eq_iff_eq_add] at hh
  exact mem_filter.mpr ⟨h,x.2,Prod.ext hh (by simp)⟩

lemma tri_affcomb {x y z : V} (hxy : x.2 ≠ y.2) (hxz : x.2 ≠ z.2) (hyz : y.2 ≠ z.2) :
    dir y z = dir x y + ((x.2-z.2)/(y.2-z.2)) • (dir x z-dir x y) := by
  apply (smul_right_injective _ (sub_ne_zero.mpr hyz))
  dsimp only
  rw [dir_spec hyz,smul_add,smul_smul,mul_div_cancel₀ _ (sub_ne_zero.mpr hyz),smul_sub,dir_spec hxz]
  linear_combination (norm := module) dir_spec hxy

lemma tri_ne {x y z : V} (hxy : x.2 ≠ y.2) (hxz : x.2 ≠ z.2) (hyz : y.2 ≠ z.2)
    (h : dir x z ≠ dir x y) : dir y z ≠ dir x y := by
  intro heq
  rw [tri_affcomb hxy hxz hyz,add_eq_left,smul_eq_zero] at heq
  exact heq.elim (div_ne_zero (sub_ne_zero.mpr hxz) (sub_ne_zero.mpr hyz)) (fun hh ↦ h (sub_eq_zero.mp hh))

lemma tri_shift {x y z : V} (hxy : x.2 ≠ y.2) (hxz : x.2 ≠ z.2) (hyz : y.2 ≠ z.2)
    (hde : (dir x z).1 ≠ (dir x y).1) : pr (dir y z) x = pr (dir y z) y +
      (z.2-y.2) • shifts (dir y z) (dir x y) (dir x z) := by
  have ht := congrArg Prod.fst (tri_affcomb hxy hxz hyz)
  change (dir y z).1 = (dir x y).1 + (x.2-z.2)/(y.2-z.2)*((dir x z).1-(dir x y).1) at ht
  rw [pr_spec hxy,shifts,smul_smul]
  congr 2
  rw [ht]; field_simp [sub_ne_zero.mpr hyz,sub_ne_zero.mpr hde]; ring

lemma two_rays_determine {x x' y z : V} (hxy : x.2 ≠ y.2) (hxz : x.2 ≠ z.2)
    (hxy' : x'.2 ≠ y.2) (hxz' : x'.2 ≠ z.2) (hd : dir x y=dir x' y)
    (he : dir x z=dir x' z) (hne : dir x z ≠ dir x y) : x=x' := by
  have hy := dir_spec hxy'; rw [← hd] at hy
  have hz := dir_spec hxz'; rw [← he] at hz
  have hh : (x.2-x'.2) • (dir x z-dir x y) = 0 := by
    linear_combination (norm := module) dir_spec hxz - hz - dir_spec hxy + hy
  have h := sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne))
  rw [← h,dir_spec hxy,sub_left_inj] at hy
  exact Prod.ext hy h

def Secs (B : Finset P) : Finset ST4.Ln := ((B ×ˢ B).filter fun de ↦ de.1 ≠ de.2).image fun de ↦ sec de.1 de.2

def rays (B : Finset P) (u : P) : Finset (P×P) := (B ×ˢ B).filter fun de ↦
  de.2 ≠ de.1 ∧ u ≠ de.1 ∧ ST4.onLine (sec de.1 de.2) u

def allowedShifts (B : Finset P) (u : P) : Finset P := (rays B u).image fun de ↦ shifts u de.1 de.2

lemma mem_rays {B u d e} : (d,e) ∈ rays B u ↔ d ∈ B ∧ e ∈ B ∧ e ≠ d ∧ u ≠ d ∧ ST4.onLine (sec d e) u := by
  simp only [rays,mem_filter,mem_product,and_assoc]

lemma rays_sec_card {B : Finset P} (hB : Cap B) (hbix : Set.InjOn (fun d : P ↦ d.1) B) (u : P) :
    (rays B u).card ≤ 16 * ((Secs B).filter fun l ↦ ST4.onLine l u).card := by
  apply card_le_mul_card_image_of_maps_to (f:=fun de ↦ sec de.1 de.2) ?_ 16 ?_
  · rintro ⟨d,e⟩ h
    obtain ⟨hd,he,hn,_,hl⟩ := mem_rays.mp h
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(d,e),mem_filter.mpr ⟨mem_product.mpr ⟨hd,he⟩,hn.symm⟩,rfl⟩,hl⟩
  · intro l hl
    have sub : ((rays B u).filter fun de ↦ sec de.1 de.2=l) ⊆ B.filter (ST4.onLine l) ×ˢ B.filter (ST4.onLine l) := by
      rintro ⟨d,e⟩ hde
      obtain ⟨hm,rfl⟩ := mem_filter.mp hde
      obtain ⟨hd,he,hn,_,_⟩ := mem_rays.mp hm
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hd,on_sec_left ..⟩,mem_filter.mpr ⟨he,on_sec_right (fun h ↦ hn (hbix he hd h))⟩⟩
    have h := card_le_card sub
    rw [card_product] at h
    exact h.trans (Nat.mul_le_mul (cap_onLine hB l) (cap_onLine hB l))

lemma shifts_card {B : Finset P} (hB : Cap B) (hbix : Set.InjOn (fun d : P ↦ d.1) B) (u : P) :
    (allowedShifts B u).card ≤ 4*B.card := by
  apply (card_image_le ..).trans
  apply card_le_mul_card_image_of_maps_to (f:=Prod.fst) ?_ 4 ?_
  · rintro ⟨d,e⟩ h; exact (mem_rays.mp h).1
  · intro d hd
    apply le_trans (card_le_card_of_injOn Prod.snd (t:=B.filter (ST4.onLine (sec d u))) ?_ ?_) (cap_onLine hB _)
    · rintro ⟨d',e⟩ h
      have hm : (d',e) ∈ rays B u := (mem_filter.mp h).1
      have hh : d' = d := (mem_filter.mp h).2
      subst d
      obtain ⟨hd,he,hn,hu,hl⟩ := mem_rays.mp hm
      have hr := on_sec_right (fun h ↦ hn (hbix he hd h))
      have hne : u.1 ≠ d'.1 := by
        intro heq; apply hu; apply Prod.ext heq; change u.2 = ST4.eval _ u.1 at hl
        exact hl.trans ((congrArg (ST4.eval (sec d' e)) heq).trans (on_sec_left d' e).symm)
      exact mem_filter.mpr ⟨he,(sec_of_on (on_sec_left d' e) hl hne).symm ▸ hr⟩
    · rintro ⟨a,b⟩ ha ⟨c,e⟩ hc h
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm) h

def goodX (X : Finset V) (B : Finset P) (y z : V) := X.filter fun x ↦
  Adj B x y ∧ Adj B x z ∧ dir x z ≠ dir x y

lemma common_le_good {X : Finset V} (hX : Cap X) (B : Finset P) {y z : V} (h : y.2 ≠ z.2) :
    (X.filter fun x ↦ Adj B x y ∧ Adj B x z).card ≤ (goodX X B y z).card+4 := by
  let u := dir y z
  have sub : (X.filter fun x ↦ Adj B x y ∧ Adj B x z) ⊆ goodX X B y z ∪ fiber X (pr u) (pr u y) := by
    intro x hx
    obtain ⟨hX,⟨hxy,h₁⟩,hxz,h₂⟩ := mem_filter.mp hx
    by_cases he : dir x z=dir x y
    · have hu : u=dir x y := by simp [u,tri_affcomb hxy hxz h,he]
      apply mem_union_right; simp only [fiber,mem_filter,hu]; exact ⟨hX, pr_eq hxy⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hX,⟨hxy,h₁⟩,⟨hxz,h₂⟩,he⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left (pr_fiber hX u _) _))

lemma good_le_rays (X : Finset V) {B : Finset P} (hbix : Set.InjOn (fun d : P ↦ d.1) B)
    {y z : V} (h : y.2 ≠ z.2) : (goodX X B y z).card ≤ (rays B (dir y z)).card := by
  apply card_le_card_of_injOn (fun x ↦ (dir x y,dir x z))
  · intro x hx
    obtain ⟨_,⟨hxy,hd⟩,⟨hxz,he⟩,hde⟩ := mem_filter.mp hx
    refine mem_rays.mpr ⟨hd,he,hde,tri_ne hxy hxz h hde,?_⟩
    exact tri_affcomb hxy hxz h ▸ on_affcomb (on_sec_left ..) (on_sec_right fun h ↦ hde (hbix he hd h)) _
  · intro x hx x' hx' hpair
    obtain ⟨_,⟨hxy,hd⟩,⟨hxz,he⟩,hde⟩ := mem_filter.mp hx
    obtain ⟨_,⟨hxy',_⟩,⟨hxz',_⟩,_⟩ := mem_filter.mp hx'
    exact two_rays_determine hxy hxz hxy' hxz' (congrArg Prod.fst hpair) (congrArg Prod.snd hpair) hde

theorem mem_fiber {α β : Type*} {S : Finset α} {f : α → β} {b : β} {a : α} : a ∈ fiber S f b ↔ a ∈ S ∧ f a=b := by simp [fiber]

abbrev Ht := P × ℝ
def hol (u : P) (yz : V × V) : Ht := (pr u yz.1, yz.2.2-yz.1.2)
lemma good_le_matches {X : Finset V} (hX : Cap X) {B : Finset P} (hbix : Set.InjOn (fun d : P ↦ d.1) B)
    {y z : V} (h : y.2 ≠ z.2) : (goodX X B y z).card ≤
      4 * ((allowedShifts B (dir y z)).filter fun t ↦ mapH (hol (dir y z) (y,z)) t ∈ X.image (pr (dir y z))).card := by
  let u := dir y z
  let f x := shifts u (dir x y) (dir x z)
  have hgood {x} (hx : x ∈ goodX X B y z) : (dir x y,dir x z) ∈ rays B u ∧
      mapH (hol u (y,z)) (f x) = pr u x := by
    obtain ⟨hm,⟨hxy,hd⟩,⟨hxz,he⟩,hne⟩ := mem_filter.mp hx
    have ha : (dir x z).1 ≠ (dir x y).1 := fun heq ↦ hne (hbix he hd heq)
    exact ⟨mem_rays.mpr ⟨hd,he,hne,tri_ne hxy hxz h hne,(show u = _ from tri_affcomb hxy hxz h) ▸
      on_affcomb (on_sec_left ..) (on_sec_right ha) _⟩,(tri_shift hxy hxz h ha).symm⟩
  apply card_le_mul_card_image_of_maps_to (f:=f) ?_ 4 ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_image.mpr ⟨_,(hgood hx).1,rfl⟩,(hgood hx).2 ▸ mem_image_of_mem _ (mem_filter.mp hx).1⟩
  · intro t ht
    apply le_trans (card_le_card ?_) (pr_fiber hX u (mapH (hol u (y,z)) t))
    intro x hx
    have hh : x∈goodX X B y z ∧ f x = t := mem_filter.mp hx
    simp only [fiber,mem_filter]
    exact ⟨(mem_filter.mp hh.1).1,((hgood hh.1).2).symm.trans (congrArg _ hh.2)⟩

lemma dir_fiber_le {Y : Finset V} (hY : Cap Y) (iy : Set.InjOn (fun y : V ↦ y.2) Y)
    (E : Finset (V×V)) (hs : ∀ yz ∈ E, yz.1∈Y ∧ yz.2∈Y ∧ yz.1≠yz.2) (u : P) :
    (fiber E (fun yz ↦ dir yz.1 yz.2) u).card ≤ 4*Y.card := by
  apply card_le_mul_card_image_of_maps_to (f:=Prod.fst) ?_ 4 ?_
  · intro yz h; exact (hs yz (mem_fiber.mp h).1).1
  · intro y hy
    apply le_trans (card_le_card_of_injOn Prod.snd (t:=fiber Y (pr u) (pr u y)) ?_ ?_) (pr_fiber hY u _)
    · rintro ⟨a,b⟩ hh
      have hh' : (a,b)∈E ∧ dir a b=u ∧ a=y := by simpa [fiber,and_assoc] using hh
      obtain ⟨hm,hu,rfl⟩ := hh'
      obtain ⟨ha,hb,hne⟩ := hs (a,b) hm
      apply mem_fiber.mpr
      exact ⟨hb,hu ▸ (pr_eq (fun h ↦ hne (iy ha hb h))).symm⟩
    · intro ab ha cd hc h; exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm) h

lemma hol_card {Y : Finset V} (hY : Cap Y) (iy : Set.InjOn (fun y : V ↦ y.2) Y)
    (E : Finset (V×V)) (hs : ∀ yz ∈ E, yz.1∈Y ∧ yz.2∈Y ∧ yz.1≠yz.2) (u : P) :
    (fiber E (fun yz ↦ dir yz.1 yz.2) u).card ≤
      4*((fiber E (fun yz ↦ dir yz.1 yz.2) u).image (hol u)).card := by
  let A := fiber E (fun yz ↦ dir yz.1 yz.2) u
  apply card_le_mul_card_image_of_maps_to (f:=hol u) (fun ab hab ↦ mem_image_of_mem _ hab) 4 ?_
  intro h hh
  apply le_trans (card_le_card_of_injOn Prod.fst (t:=fiber Y (pr u) h.1) ?_ ?_) (pr_fiber hY u _)
  · intro yz hyz
    have he : yz∈E ∧ dir yz.1 yz.2=u ∧ hol u yz=h := by simpa [fiber,and_assoc] using hyz
    apply mem_fiber.mpr
    exact ⟨(hs yz he.1).1,congrArg Prod.fst he.2.2⟩
  · intro yz h₁ ab h₂ hf
    have hr (cd : V×V) (hc : cd ∈ A.filter (fun cd ↦ hol u cd=h)) : cd.2∈Y ∧ cd.2.2-cd.1.2=h.2 := by
      have h3 : cd∈E ∧ dir cd.1 cd.2=u ∧ hol u cd=h := by simpa [A,fiber,and_assoc] using hc
      exact ⟨(hs cd h3.1).2.1,congrArg Prod.snd h3.2.2⟩
    have hr₁ := hr yz h₁; have hr₂ := hr ab h₂
    apply Prod.ext hf (iy hr₁.1 hr₂.1 ?_)
    have hft := congrArg Prod.snd hf
    linarith only [hr₁.2,hr₂.2,hft]

end Scene4
