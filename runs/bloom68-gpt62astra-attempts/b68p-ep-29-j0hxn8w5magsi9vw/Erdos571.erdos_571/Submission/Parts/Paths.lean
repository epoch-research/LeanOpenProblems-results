import Submission.Parts.Pattern

/-! Counting tools for finite families of positioned paths. The length parameter of `Seq`
counts edges. Indices passed to `pt` are ordinary naturals, clipped at the last vertex. -/
namespace ET.LinkProof
open Finset
noncomputable section

variable {α β γ V : Type} {n m j o : ℕ}

open Classical in
def fib (S : Finset α) (f : α → β) (y : β) := S.filter (fun x => f x = y)
@[simp] lemma mem_fib {S : Finset α} {f : α → β} {x : α} {y : β} :
    x ∈ fib S f y ↔ x ∈ S ∧ f x = y := by simp [fib]
lemma fib_mono {S T : Finset α} (h : S ⊆ T) (f : α → β) (y : β) : fib S f y ⊆ fib T f y :=
  fun _ hx => mem_fib.mpr ⟨h (mem_fib.mp hx).1, (mem_fib.mp hx).2⟩
open Classical in
lemma count_cover (S : Finset α) (T : Finset β) (F : β → Finset α) (q : ℕ)
    (hc : ∀ x ∈ S, ∃ y ∈ T, x ∈ F y) (hb : ∀ y ∈ T, (F y).card ≤ q) : S.card ≤ T.card*q :=
  (card_le_card (t := T.biUnion F) fun x hx => mem_biUnion.mpr (hc x hx)).trans
    (card_biUnion_le_card_mul T F q hb)
lemma count_fib (S : Finset α) (T : Finset β) (f : α → β) (q : ℕ)
    (hm : ∀ x ∈ S, f x ∈ T) (hb : ∀ y ∈ T, (fib S f y).card ≤ q) : S.card ≤ T.card*q :=
  count_cover S T _ q (fun x hx => ⟨f x, hm x hx, mem_fib.mpr ⟨hx,rfl⟩⟩) hb
lemma big_fib (S : Finset α) (T : Finset β) (f : α → β) (ht : T.Nonempty)
    (hm : ∀ x ∈ S, f x ∈ T) : ∃ y ∈ T, S.card ≤ T.card * (fib S f y).card := by
  obtain ⟨y,hy,h⟩ := T.exists_max_image (fun y => (fib S f y).card) ht
  exact ⟨y,hy,count_fib _ _ _ _ hm h⟩
lemma count_inj {S : Finset α} {T : Finset β} (f : α → β) (hf : ∀ x ∈ S, f x ∈ T)
    (hi : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) : S.card ≤ T.card :=
  card_le_card_of_injOn f hf (fun x hx y hy => hi x hx y hy)

abbrev Seq (V : Type) (n : ℕ) := Fin (n+1) → V

def pt (p : Seq V n) (i : ℕ) : V := p ⟨min i n, by omega⟩
lemma pt_eq (p : Seq V n) {i : ℕ} (hi : i ≤ n) : pt p i = p ⟨i, by omega⟩ :=
  congrArg p (Fin.ext (Nat.min_eq_left hi))
@[simp] lemma pt_val (p : Seq V n) (i : Fin (n+1)) : pt p i = p i := pt_eq p (by omega)
lemma seq_ext {p q : Seq V n} (h : ∀ i, i ≤ n → pt p i = pt q i) : p = q := by
  funext i; simpa using h i (by omega)

def seg (o j : ℕ) (p : Seq V n) : Seq V j := fun i => pt p (o+i)
lemma pt_seg (p : Seq V n) (o j : ℕ) {i : ℕ} (h : i ≤ j) : pt (seg o j p) i = pt p (o+i) := by
  rw [pt_eq _ h]; rfl
lemma seg_seg (p : Seq V n) (o j a l : ℕ) (h : a+l ≤ j) : seg a l (seg o j p) = seg (o+a) l p := by
  funext i; simp only [seg, pt_eq _ (show a+i ≤ j by omega), Nat.add_assoc]
lemma seg_all (p : Seq V n) : seg 0 n p = p := by funext i; simp [seg]

def ends (p : Seq V n) := (pt p 0, pt p n)
def Walks (G : SimpleGraph V) (p : Seq V n) := ∀ i, i < n → G.Adj (pt p i) (pt p (i+1))
lemma walk_seg {G : SimpleGraph V} {p : Seq V n} (hp : Walks G p) (h : o+j ≤ n) :
    Walks G (seg o j p) := by
  intro i hi; rw [pt_seg _ _ _ (by omega), pt_seg _ _ _ (by omega), ← Nat.add_assoc]; exact hp _ (by omega)

open Classical in
def subfam (P : Finset (Seq V n)) (o j : ℕ) := P.image (seg o j)
open Classical in
lemma subfam_mono {P T : Finset (Seq V n)} (h : P ⊆ T) (o j : ℕ) : subfam P o j ⊆ subfam T o j := image_subset_image h
lemma subfam_subfam (P : Finset (Seq V n)) (o j a l : ℕ) (h : a+l ≤ j) :
    subfam (subfam P o j) a l = subfam P (o+a) l := by
  classical
  simp only [subfam,image_image,Function.comp_def, seg_seg _ _ _ _ _ h]
def Thin (P : Finset (Seq V n)) (m B : ℕ) := ∀ o l, o+l ≤ n → l ≤ m → ∀ z : V × V,
  (fib (subfam P o l) ends z).card ≤ B
lemma thin_mono {P T : Finset (Seq V n)} {B m} (h : P ⊆ T) (hT : Thin T m B) : Thin P m B := by
  intro o l hl hm z; exact (card_le_card (fib_mono (subfam_mono h _ _) _ _)).trans (hT _ _ hl hm z)
lemma thin_seg {P : Finset (Seq V n)} {B m} (hT : Thin P m B) (h : o+j ≤ n) : Thin (subfam P o j) m B := by
  intro a l hl hm z; rw [subfam_subfam _ _ _ _ _ hl]; exact hT _ _ (by omega) hm z
lemma thin_one (P : Finset (Seq V n)) : Thin P 1 1 := by
  intro o l _ hl z
  apply card_le_one.mpr; intro p hp q hq
  have he := (mem_fib.mp hp).2.trans (mem_fib.mp hq).2.symm
  apply seq_ext; intro i hi
  rcases show i = 0 ∨ i = l by omega with rfl | rfl
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

lemma join_ext {p q : Seq V n} {i : ℕ} (hi : i ≤ n)
    (h : seg 0 i p = seg 0 i q) (h' : seg i (n-i) p = seg i (n-i) q) : p = q := by
  apply seq_ext; intro t ht
  by_cases hti : t ≤ i
  · simpa [pt_seg _ _ _ hti] using congrArg (pt · t) h
  · have hti' : t-i ≤ n-i := by omega
    simpa [pt_seg _ _ _ hti',show i+(t-i)=t by omega] using congrArg (pt · (t-i)) h'

/-- Count a family pinned at both ends and an intermediate vertex by cutting in two. -/
lemma split_bound {P : Finset (Seq V n)} {B m} (hT : Thin P m B) {i : ℕ} (hi : i ≤ n)
    (h₁ : i ≤ m) (h₂ : n-i ≤ m) (S : Finset (Seq V n)) (hs : S ⊆ P) (x y z : V)
    (hp : ∀ p ∈ S, ends p = (x,y) ∧ pt p i = z) : S.card ≤ B*B := by
  classical
  let L := fib (subfam P 0 i) ends (x,z)
  let R := fib (subfam P i (n-i)) ends (z,y)
  calc
    S.card ≤ (L ×ˢ R).card := count_inj (fun p => (seg 0 i p, seg i (n-i) p)) (by
      intro p h; obtain ⟨he,hz⟩ := hp p h
      have hx := congrArg Prod.fst he; have hy := congrArg Prod.snd he
      change pt p 0 = x at hx; change pt p n = y at hy
      apply mem_product.mpr; constructor <;> apply mem_fib.mpr <;> constructor
      · exact mem_image_of_mem _ (hs h)
      · simp [ends, pt_seg, hx, hz]
      · exact mem_image_of_mem _ (hs h)
      · simp [ends, pt_seg, Nat.add_sub_of_le hi, hz, hy])
      (fun _ _ _ _ h => join_ext hi (congrArg Prod.fst h) (congrArg Prod.snd h))
    _ ≤ _ := by rw [card_product]; exact Nat.mul_le_mul (hT _ _ (by omega) h₁ _) (hT _ _ (by omega) h₂ _)

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Neighbors of each vertex can be labeled injectively with `D` labels. -/
lemma neighbor_labels {D : ℕ} (hD : 0 < D) (hdeg : ∀ x, G.degree x ≤ D) :
    ∃ lab : V → V → Fin D, ∀ x u v, G.Adj x u → G.Adj x v → lab x u = lab x v → u = v := by
  classical
  let : NeZero D := ⟨hD.ne'⟩
  have emb (x : V) : Nonempty (G.neighborFinset x ↪ Fin D) := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_fin, G.card_neighborFinset_eq_degree]; exact hdeg x)
  let lab (x y : V) : Fin D := if h : y ∈ G.neighborFinset x then (emb x).some ⟨y,h⟩ else 0
  refine ⟨lab, ?_⟩; intro x u v hu hv he
  have hu' := (G.mem_neighborFinset _ _).mpr hu; have hv' := (G.mem_neighborFinset _ _).mpr hv
  simp only [lab, dif_pos hu', dif_pos hv'] at he
  exact congrArg Subtype.val ((emb x).some.injective he)

/-- Prescribing a contiguous segment leaves at most one degree factor per remaining edge. -/
lemma extend_bound {D : ℕ} (hD : 0 < D) (hdeg : ∀ x, G.degree x ≤ D)
    {P : Finset (Seq V n)} (hP : ∀ p ∈ P, Walks G p) (h : o+j ≤ n)
    (T : Finset (Seq V j)) (ht : ∀ p ∈ P, seg o j p ∈ T) : P.card ≤ T.card * D^(n-j) := by
  classical
  obtain ⟨lab, hinj⟩ := neighbor_labels G hD hdeg
  let left (p : Seq V n) (i : Fin o) := lab (pt p (i+1)) (pt p i)
  let right (p : Seq V n) (i : Fin (n-(o+j))) := lab (pt p (o+j+i)) (pt p (o+j+i+1))
  let code (p : Seq V n) := (seg o j p, (left p, right p))
  have hh : P.card ≤ (T ×ˢ (univ : Finset ((Fin o → Fin D) × (Fin (n-(o+j)) → Fin D)))).card := by
    apply count_inj code (fun p hp => mem_product.mpr ⟨ht p hp,mem_univ _⟩)
    intro p hp q hq eq
    have he := congrArg Prod.fst eq
    have hl := congrArg (fun z => z.2.1) eq
    have hr := congrArg (fun z => z.2.2) eq
    have hs (i : ℕ) (hi : i ≤ j) : pt p (o+i) = pt q (o+i) := congrFun he ⟨i,by omega⟩
    have hback (a : ℕ) (ha : a ≤ o) : pt p (o-a) = pt q (o-a) := by
      induction a with
      | zero => simpa using hs 0 (by omega)
      | succ a ih =>
        let t := o-(a+1)
        have ht' : t+1 = o-a := by dsimp [t]; omega
        have hsame : pt p (t+1) = pt q (t+1) := ht' ▸ ih (by omega)
        have e := congrFun hl (⟨t,by dsimp [t]; omega⟩ : Fin o)
        change lab (pt p (t+1)) (pt p t) = lab (pt q (t+1)) (pt q t) at e
        rw [← hsame] at e
        exact hinj _ _ _ (hP p hp t (by dsimp [t]; omega)).symm (hsame ▸ (hP q hq t (by dsimp [t]; omega)).symm) e
    have hfwd (a : ℕ) (ha : o+j+a ≤ n) : pt p (o+j+a) = pt q (o+j+a) := by
      induction a with
      | zero => simpa using hs j (le_refl _)
      | succ a ih =>
        have hsame := ih (by omega)
        have e := congrFun hr (⟨a,by omega⟩ : Fin (n-(o+j)))
        change lab (pt p (o+j+a)) _ = lab (pt q (o+j+a)) _ at e
        rw [← hsame] at e
        exact hinj _ _ _ (hP p hp (o+j+a) (by omega)) (hsame ▸ hP q hq (o+j+a) (by omega)) e
    apply seq_ext; intro i hi
    by_cases hlo : i ≤ o
    · simpa [show o-(o-i)=i by omega] using hback (o-i) (by omega)
    by_cases hhi : i ≤ o+j
    · simpa [show o+(i-o)=i by omega] using hs (i-o) (by omega)
    · simpa [show o+j+(i-(o+j))=i by omega] using hfwd (i-(o+j)) (by omega)
  simpa [← pow_add,show o+(n-(o+j))=n-j by omega] using hh

lemma start_bound {D : ℕ} (hD : 0 < D) (hdeg : ∀ x, G.degree x ≤ D)
    {P : Finset (Seq V n)} (hP : ∀ p ∈ P, Walks G p) (x : V) (hx : ∀ p ∈ P, pt p 0 = x) :
    P.card ≤ D^n := by
  classical
  have h := extend_bound G hD hdeg hP (o := 0) (j := 0) (by omega) {fun _ => x} (by
    intro p hp; simp only [mem_singleton]; funext i; have : i = 0 := Fin.ext (by omega)
    simpa [this, seg] using hx p hp)
  simpa using h

end
end ET.LinkProof
