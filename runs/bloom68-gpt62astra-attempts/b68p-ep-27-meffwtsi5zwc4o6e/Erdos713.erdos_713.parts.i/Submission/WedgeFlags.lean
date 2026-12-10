import Submission.WedgeBase

/-! Linear-sized disjoint oriented flags and their intersection mass. The flags need not be
separated from the port universe: each port differs from its *own* two endpoints. -/
namespace E713.Wedge
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X]
abbrev Edge (X : Type*) := X × X

def ends (f : Edge X) : Finset X := {f.1, f.2}
def dirs (G : SimpleGraph X) := (univ : Finset (Edge X)).filter (fun f => G.Adj f.1 f.2)

def ports (G : SimpleGraph X) (P : Edge X → X → Prop) (f : Edge X) :=
  (nb G f.2).filter (fun z => z ≠ f.1 ∧ P f z)

def weight (G : SimpleGraph X) (P : Edge X → X → Prop) := ∑ f ∈ dirs G, (ports G P f).card

/-- Packing data with reciprocal lower bounds at scale `m`. -/
structure Pool (G : SimpleGraph X) (P : Edge X → X → Prop) (a m : ℕ) where
  F : Finset (Edge X)
  ok : F ⊆ dirs G
  sep : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → Disjoint (ends f) (ends g)
  many : m^2 ≤ a * F.card
  rich : ∀ f ∈ F, m ≤ a * (ports G P f).card

@[simp] theorem mem_dirs {G : SimpleGraph X} {f} : f ∈ dirs G ↔ G.Adj f.1 f.2 := by simp [dirs]
@[simp] theorem mem_ports {G : SimpleGraph X} {P f z} : z ∈ ports G P f ↔ G.Adj f.2 z ∧ z ≠ f.1 ∧ P f z := by simp [ports]

theorem card_dirs {G : SimpleGraph X} {D : ℕ} (hd : ∀ x, (nb G x).card ≤ D) :
    (dirs G).card ≤ Fintype.card X * D := by
  unfold dirs; rw [card_filter, ← univ_product_univ, sum_product' _ _ (fun x y => if G.Adj x y then (1:ℕ) else 0)]
  simpa [← card_filter, nb] using sum_le_sum (s := univ) fun x _ => hd x

theorem around {G : SimpleGraph X} {D : ℕ} (hd : ∀ x, (nb G x).card ≤ D) (x : X) :
    ((dirs G).filter (fun f => x ∈ ends f)).card ≤ 2*D := by
  have hh : (dirs G).filter (fun f => x ∈ ends f) ⊆ ((nb G x).image (x, ·)) ∪ ((nb G x).image (·, x)) := by
    rintro ⟨a,b⟩ hf
    obtain ⟨hab,h⟩ := mem_filter.mp hf
    rcases (show x = a ∨ x = b by simpa [ends] using h) with rfl|rfl
    · exact mem_union_left _ (mem_image.mpr ⟨b,mem_nb.mpr (mem_dirs.mp hab),rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨a,mem_nb.mpr (mem_dirs.mp hab).symm,rfl⟩)
  have := (card_le_card hh).trans (card_union_le _ _)
  grind [card_image_le]

/-- Maximal endpoint-disjoint subfamily of the good flags. -/
theorem packing {G : SimpleGraph X} {D} (hd : ∀ x, (nb G x).card ≤ D) (A : Finset (Edge X))
    (hA : A ⊆ dirs G) : ∃ F ⊆ A, (∀ f ∈ F, ∀ g ∈ F, f ≠ g → Disjoint (ends f) (ends g)) ∧
      A.card ≤ F.card * (4*D) := by
  let nice (F : Finset (Edge X)) := ∀ f ∈ F, ∀ g ∈ F, f ≠ g → Disjoint (ends f) (ends g)
  let families := A.powerset.filter nice
  obtain ⟨F,hF,hmax⟩ := families.exists_max_image card ⟨∅,by simp [families,nice]⟩
  obtain ⟨hFA,hn⟩ : F ⊆ A ∧ nice F := by simpa [families] using hF
  let U := F.biUnion ends
  have cover : A ⊆ hits (dirs G) ends U := by
    intro f hf; refine mem_hits.mpr ⟨hA hf, ?_⟩
    by_contra! no
    have nf : f ∉ F := fun h => no f.1 (mem_biUnion.mpr ⟨f,h,by simp [ends]⟩) (by simp [ends])
    have dis {g} (hg : g ∈ F) : Disjoint (ends f) (ends g) := disjoint_left.mpr fun x hx hx' => no x (mem_biUnion.mpr ⟨g,hg,hx'⟩) hx
    have ni : nice (insert f F) := by
      intro i hi j hj hne
      by_cases e : i=f
      · subst i; exact dis ((mem_insert.mp hj).resolve_left hne.symm)
      have hi' := (mem_insert.mp hi).resolve_left e
      by_cases e' : j=f
      · subst j; exact (dis hi').symm
      exact hn _ hi' _ ((mem_insert.mp hj).resolve_left e') hne
    have := hmax (insert f F) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hf hFA),ni⟩)
    simp [nf] at this
  have hu : U.card ≤ F.card * 2 := calc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _ ∈ F, 2 := sum_le_sum fun f _ => by simpa [ends] using card_insert_le f.1 ({f.2} : Finset X)
    _ = _ := by simp
  refine ⟨F,hFA,hn,(card_le_card cover).trans ((card_hits (fun x _ => around hd x)).trans ?_)⟩
  calc _ ≤ (F.card*2)*(2*D) := Nat.mul_le_mul_right _ hu
       _ = _ := by ring

def packConst (d C : ℕ) := 8*d*C^2 + 2*d*C

theorem sample {G : SimpleGraph X} {P : Edge X → X → Prop} {m C d : ℕ}
    (hm : 0 < m) (hc : 0 < C) (hn : Fintype.card X ≤ m^2)
    (hd : ∀ x, (nb G x).card ≤ C*m) (big : m^4 ≤ d * weight G P) :
    Nonempty (Pool G P (packConst d C) m) := by
  let A := (dirs G).filter (fun f => m ≤ (2*(C*d))*(ports G P f).card)
  have he := (card_dirs hd).trans (Nat.mul_le_mul_right _ hn)
  have hbig : C*m^4 ≤ (C*d) * ∑ f ∈ dirs G, (ports G P f).card := by simpa [weight,mul_assoc] using Nat.mul_le_mul_left C big
  have hh := prune (T := m) (D := C*m) (by nlinarith only [Nat.mul_le_mul_right m he] : (dirs G).card * m ≤ C*m^4)
    (fun (f : Edge X) (_ : f ∈ dirs G) => (card_filter_le _ _).trans (hd f.2) : ∀ f ∈ dirs G, (ports G P f).card ≤ C*m) hbig
  change _ ≤ (2*(C*d)) * (A.card * (C*m)) at hh
  obtain ⟨F,hFA,hsep,hcard⟩ := packing hd A (filter_subset ..)
  have h₁ : (C*m^2)*m^2 ≤ (C*m^2)*((8*d*C^2)*F.card) := by
    nlinarith only [hh, Nat.mul_le_mul_left (2*(C*d)*(C*m)) hcard]
  refine ⟨⟨F, fun f hf => (mem_filter.mp (hFA hf)).1,hsep, ?_, ?_⟩⟩
  · apply (Nat.le_of_mul_le_mul_left h₁ (by positivity)).trans
    unfold packConst; gcongr; omega
  · intro f hf; apply (mem_filter.mp (hFA hf)).2.trans
    unfold packConst; gcongr; nlinarith only [Nat.zero_le (8*d*C^2)]

variable {G : SimpleGraph X} {P : Edge X → X → Prop} {a m : ℕ} (A : Pool G P a m)

theorem Pool.coord {f g : Edge X} (hf : f ∈ A.F) (hg : g ∈ A.F) (e : ¬Disjoint (ends f) (ends g)) : f = g := by
  by_contra h; exact e (A.sep f hf g hg h)

theorem Pool.cinj : (A.F : Set (Edge X)).InjOn Prod.snd := by
  intro f hf g hg e; exact A.coord hf hg (not_disjoint_iff_nonempty_inter.mpr ⟨f.2,by simp [ends,e]⟩)

theorem Pool.ainj : (A.F : Set (Edge X)).InjOn Prod.fst := by
  intro f hf g hg e; exact A.coord hf hg (not_disjoint_iff_nonempty_inter.mpr ⟨f.1,by simp [ends,e]⟩)

theorem Pool.size : A.F.card ≤ Fintype.card X := by
  simpa using card_le_card_of_injOn Prod.snd (t := univ) (fun _ _ => mem_univ _) A.cinj

theorem Pool.multiplicity (z : X) : (A.F.filter (fun f => z ∈ ports G P f)).card ≤ (nb G z).card :=
  card_le_card_of_injOn Prod.snd (fun _ h => mem_nb.mpr (mem_ports.mp (mem_filter.mp h).2).1.symm)
    (A.cinj.mono (filter_subset ..))

/-- Ordered distinct-flag intersection mass. -/
def shared (G : SimpleGraph X) (P : Edge X → X → Prop) (f g : Edge X) :=
  if f = g then ∅ else ports G P f ∩ ports G P g

theorem Pool.mass {C} (hm : 0 < m) (hn : Fintype.card X ≤ m^2) (hd : ∀ x, (nb G x).card ≤ C*m)
    (large : 2*a^4*C ≤ m) :
    m^4 ≤ (2*a^4) * ∑ f ∈ A.F, ∑ g ∈ A.F, (shared G P f g).card := by
  let S := ports G P; let D := fun z => (A.F.filter (fun f => z ∈ S f)).card
  have fi : ∑ f ∈ A.F, (S f).card = ∑ z, D z := by
    simp only [D,card_filter]; rw [sum_comm]; apply sum_congr rfl
    intro f _; simp
  have ht := sum_le_sum A.rich
  change _ ≤ ∑ f ∈ A.F, a * (S f).card at ht
  simp only [sum_const,smul_eq_mul,← mul_sum,fi] at ht
  have inc : m^3 ≤ a^2 * ∑ z, D z := by nlinarith only [Nat.mul_le_mul_right m A.many,Nat.mul_le_mul_left a ht]
  have cs := sq_sum_le_card_mul_sum_sq (s := univ) (f := D)
  simp only [card_univ,Nat.cast_id] at cs
  have c₂ : m^2 * m^4 ≤ m^2 * (a^4 * ∑ z, D z ^ 2) := by
    nlinarith only [Nat.pow_le_pow_left inc 2,Nat.mul_le_mul_left (a^4) (cs.trans (Nat.mul_le_mul_right _ hn))]
  have m₂ := Nat.le_of_mul_le_mul_left c₂ (by positivity)
  have diag : ∑ f ∈ A.F, (S f).card ≤ m^2*(C*m) := calc
    _ ≤ ∑ _ ∈ A.F, C*m := sum_le_sum fun f _ => (card_filter_le _ _).trans (hd f.2)
    _ = _ := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (A.size.trans hn)
  have pair (f g : Edge X) : ((S f) ∩ (S g)).card = (shared G P f g).card + if g=f then (S f).card else 0 := by
    by_cases h : f=g
    · simp [h,shared,S]
    · simp [h,Ne.symm h,shared,S]
  have square : ∑ z, D z ^ 2 = ∑ f ∈ A.F, ∑ g ∈ A.F, ((S f) ∩ (S g)).card := by
    have sqr (z : X) : D z ^ 2 = ∑ f ∈ A.F, ∑ g ∈ A.F, if z ∈ S f ∧ z ∈ S g then 1 else 0 := by
      simp only [D,sq,card_filter, sum_mul, mul_sum]; congr 1; ext f; apply sum_congr rfl
      intro g _; split_ifs <;> simp_all
    simp_rw [sqr]; rw [sum_comm]; apply sum_congr rfl; intro f _; rw [sum_comm]; apply sum_congr rfl; intro g _
    rw [← card_filter]; congr 1; ext; simp
  rw [square] at m₂
  simp_rw [pair, sum_add_distrib] at m₂
  simp only [sum_ite_eq',sum_ite_mem] at m₂
  rw [inter_self] at m₂
  nlinarith only [m₂,Nat.mul_le_mul_left (2*a^4) diag,Nat.mul_le_mul_right (m^3) large]

end
end E713.Wedge
