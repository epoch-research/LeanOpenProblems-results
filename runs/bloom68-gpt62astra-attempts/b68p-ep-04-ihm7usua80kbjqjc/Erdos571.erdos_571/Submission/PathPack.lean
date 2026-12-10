import Submission.PathCount

/-! Multiplicities of contiguous pieces of a path family. Bounds are inherited by
subfamilies and by taking a further piece. -/
namespace E571.StringPath
open Finset
variable {V : Type} {n j : ℕ}

open scoped Classical in
def ends (p : StringPath V n) := (first p,last p)

open scoped Classical in
noncomputable def parts (P : Finset (StringPath V n)) (a j : ℕ) (h : a+j ≤ n) := P.image (piece · a j h)
open scoped Classical in
noncomputable def between (Q : Finset (StringPath V j)) (e : V × V) := Q.filter (fun p => ends p = e)

open scoped Classical in
def Packed (P : Finset (StringPath V n)) (k g : ℕ) : Prop :=
  ∀ a j (h : a+j ≤ n), j ≤ k → ∀ e, (between (parts P a j h) e).card ≤ g

open scoped Classical in
theorem parts_subset {P P' : Finset (StringPath V n)} (hs : P ⊆ P') (a j : ℕ) (h : a+j ≤ n) :
    parts P a j h ⊆ parts P' a j h := image_subset_image hs

open scoped Classical in
theorem between_subset {P P' : Finset (StringPath V n)} (hs : P ⊆ P') (e) : between P e ⊆ between P' e :=
  filter_subset_filter _ hs

open scoped Classical in
theorem packed_mono {P P' : Finset (StringPath V n)} {k g : ℕ} (hs : P' ⊆ P) (hp : Packed P k g) :
    Packed P' k g := fun a j h hj e => (card_le_card (between_subset (parts_subset hs a j h) e)).trans (hp a j h hj e)

open scoped Classical in
theorem packed_part {P : Finset (StringPath V n)} {k g : ℕ} (hp : Packed P k g) (a j : ℕ) (h : a+j ≤ n) :
    Packed (parts P a j h) k g := by
  intro b m h' hm e; apply le_trans _ (hp (a+b) m (by omega) hm e)
  apply card_le_card <| between_subset ?_ e
  intro q hq; obtain ⟨p, hp, rfl⟩ := mem_image.1 hq; obtain ⟨r,hr,rfl⟩ := mem_image.1 hp
  rw [piece_piece]; exact mem_image_of_mem _ hr

open scoped Classical in
theorem packed_one (P : Finset (StringPath V n)) : Packed P 1 1 := by
  intro a j h hj e; apply card_le_one.2; intro p hp q hq
  have eq := (mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm
  have h₀ := congrArg Prod.fst eq; have h₁ := congrArg Prod.snd eq
  funext i; by_cases h : i.val = 0
  · exact (Fin.ext h : i = 0) ▸ h₀
  · exact (show i = Fin.last j from Fin.ext (by simp; omega)) ▸ h₁

open scoped Classical in
/-- The split bound used both for rich links and for conflicting light paths at a pin. -/
theorem count_split {P Q : Finset (StringPath V n)} {k g : ℕ} (hp : Packed P k g) (hs : Q ⊆ P)
    (i : Fin (n+1)) (h₁ : i.val ≤ k) (h₂ : n-i.val ≤ k) (x z y : V)
    (hf : ∀ p ∈ Q, first p = x ∧ p i = z ∧ last p = y) : Q.card ≤ g*g := by
  let f (p : StringPath V n) := piece p 0 i.val (by omega)
  let b (p : StringPath V n) := piece p i.val (n-i.val) (by omega)
  let L := between (parts P 0 i.val (by omega)) (x,z)
  let R := between (parts P i.val (n-i.val) (by omega)) (z,y)
  have he (p : StringPath V n) : last (b p) = last p := by
    apply congrArg p; apply Fin.ext; dsimp [b, piece]; omega
  have hc := card_le_card_of_injOn (s := Q) (t := L ×ˢ R) (fun p => (f p,b p)) (by
    intro p h; obtain ⟨hx,hz,hy⟩ := hf p h
    exact mem_product.2 ⟨mem_filter.2 ⟨mem_image_of_mem _ (hs h), Prod.ext hx (by simpa [f,ends,last,piece] using hz)⟩,
      mem_filter.2 ⟨mem_image_of_mem _ (hs h), Prod.ext (by simpa [b,ends,first,piece] using hz) ((he p).trans hy)⟩⟩) (by
    intro p _ q _ e; exact eq_of_pieces (by omega : i.val ≤ n) (congrArg Prod.fst e) (congrArg Prod.snd e))
  rw [card_product] at hc
  exact hc.trans (Nat.mul_le_mul (hp 0 _ _ h₁ _) (hp _ _ _ h₂ _))

open scoped Classical in
/-- A high-multiplicity pair has a path whose interior avoids any prescribed bounded set. -/
theorem link_of_rich {G : SimpleGraph V} (Q : Finset (StringPath V j)) (g : ℕ)
    (hp : Packed Q (j-1) g) (he : ∀ p ∈ Q, Edges G p ∧ Function.Injective p)
    (x y : V) (Z : Finset V) (hd : (j+1) * Z.card * (g*g) < (between Q (x,y)).card) : Link G j x y Z := by
  by_contra hn
  let s := between Q (x,y)
  let bad (i : Fin (j+1)) (v : V) := s.filter (fun p => 0 < i.val ∧ i.val < j ∧ p i = v)
  have hb i v : (bad i v).card ≤ g*g := by
    by_cases h : 0 < i.val ∧ i.val < j
    · apply count_split hp (Subset.trans (filter_subset ..) (filter_subset ..)) i (by omega) (by omega) x v y
      intro p hm; obtain ⟨hs, _, _, h₃⟩ := mem_filter.1 hm; have hh := (mem_filter.1 hs).2
      exact ⟨congrArg Prod.fst hh, h₃, congrArg Prod.snd hh⟩
    · have hem : bad i v = ∅ := eq_empty_iff_forall_notMem.2 (fun p hp => h ⟨(mem_filter.1 hp).2.1, (mem_filter.1 hp).2.2.1⟩)
      simp [hem]
  have hs : s ⊆ (univ ×ˢ Z).biUnion (fun w : Fin (j+1) × V => bad w.1 w.2) := by
    intro p h; obtain ⟨hm,eq⟩ := mem_filter.1 h; obtain ⟨he,hi⟩ := he p hm
    by_contra hh
    apply hn ⟨p,congrArg Prod.fst eq,congrArg Prod.snd eq,he,hi,?_⟩
    intro i h₁ h₂ hz; apply hh
    exact mem_biUnion.2 ⟨(i,p i),mem_product.2 ⟨mem_univ i,hz⟩, mem_filter.2 ⟨h,h₁,h₂,rfl⟩⟩
  have hc := (card_le_card hs).trans card_biUnion_le |>.trans (sum_le_sum (fun w _ => hb w.1 w.2))
  exact hd.not_ge (by simpa [s] using hc)

end E571.StringPath
