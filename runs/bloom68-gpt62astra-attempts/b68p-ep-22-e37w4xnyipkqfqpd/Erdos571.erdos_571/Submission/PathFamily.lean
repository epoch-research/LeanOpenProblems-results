import Submission.PathCount
/-! Endpoint caps and connectors from heavy fibers. -/
namespace E571.Route
open Function Finset SimpleGraph E571.Route.Seq
noncomputable section
variable {W : Type} {l j : ℕ}

def traces (P : Finset (Seq W l)) (a j : ℕ) : Finset (Seq W j) := by classical exact P.image (cut a j)
@[simp] theorem mem_traces {P : Finset (Seq W l)} {a j : ℕ} {q : Seq W j} :
    q ∈ traces P a j ↔ ∃ p ∈ P, cut a j p = q := by classical simp [traces]
theorem trace_mem {P : Finset (Seq W l)} {p : Seq W l} (hp : p ∈ P) (a j : ℕ) :
    cut a j p ∈ traces P a j := mem_traces.mpr ⟨_,hp,rfl⟩
theorem traces_mono {P Q : Finset (Seq W l)} (h : Q ⊆ P) (a j : ℕ) : traces Q a j ⊆ traces P a j := by
  classical exact image_subset_image h

def Cap (P : Finset (Seq W l)) (a j A : ℕ) := ∀ z : W × W, (fiber (traces P a j) endpoints z).card ≤ A
lemma Cap.mono {Q P : Finset (Seq W l)} {a j A B : ℕ} (h : Cap P a j A) (hs : Q ⊆ P) (hA : A ≤ B) : Cap Q a j B :=
  fun z => (card_le_card (fiber_mono (traces_mono hs _ _) _ _)).trans ((h z).trans hA)
lemma short_cap (P : Finset (Seq W l)) (a j : ℕ) (hj : j ≤ 1) : Cap P a j 1 := by
  intro z; apply card_le_one.mpr; intro p hp q hq
  exact ends_inj_short hj ((mem_fiber.mp hp).2.trans (mem_fiber.mp hq).2.symm)

def Capped (P : Finset (Seq W l)) (t A : ℕ) := ∀ a j, a+j ≤ l → j ≤ t → Cap P a j A

/-- A fixed internal coordinate splits into two shorter capped fibers. -/
lemma split_bound {P : Finset (Seq W l)} {a j i A : ℕ} {x v y : W} {s : Finset (Seq W j)}
    (hs : s ⊆ traces P a j) (hi : i ≤ j)
    (h1 : Cap P a i A) (h2 : Cap P (a+i) (j-i) A)
    (he : ∀ p ∈ s, endpoints p = (x,y) ∧ get p i = v) : s.card ≤ A*A := by
  classical
  let U := fiber (traces P a i) endpoints (x,v)
  let V := fiber (traces P (a+i) (j-i)) endpoints (v,y)
  calc s.card ≤ (U ×ˢ V).card := by
         apply card_le_card_of_injOn _ _ (split_inj i hi).injOn
         intro p hp
         obtain ⟨q,hq,hcut⟩ := mem_traces.mp (hs hp)
         obtain ⟨hends,hm⟩ := he p hp
         have hx := congrArg Prod.fst hends; have hy := congrArg Prod.snd hends
         apply mem_product.mpr; constructor <;> apply mem_fiber.mpr <;> constructor
         · dsimp only; rw [← hcut, cut_cut _ _ (by omega)]; simpa using trace_mem hq a i
         · simpa [endpoints, hm] using And.intro hx hm
         · dsimp only; rw [← hcut, cut_cut _ _ (by omega)]; exact trace_mem hq _ _
         · apply Prod.ext <;> simp_all [endpoints, show i+(j-i)=j by omega]
       _ ≤ _ := by rw [card_product]; exact Nat.mul_le_mul (h1 _) (h2 _)

/-- Endpoints with a connector avoiding the interior of any bounded taboo set. -/
def Flexible (G : SimpleGraph W) (j L : ℕ) (x y : W) := ∀ F : Finset W, F.card ≤ L →
  ∃ p : Seq W j, Walk G p ∧ Injective p ∧ endpoints p = (x,y) ∧
    ∀ i, 0 < i → i < j → get p i ∉ F

lemma rich_flexible {P : Finset (Seq W l)} {a j A L : ℕ} (G : SimpleGraph W)
    (hw : ∀ p ∈ P, Walk G p ∧ Injective p) (ha : a+j ≤ l)
    (hc : ∀ b i, b+i ≤ l → i < j → Cap P b i A) {x y : W}
    (hr : (j+1)*L*(A*A) < (fiber (traces P a j) endpoints (x,y)).card) : Flexible G j L x y := by
  classical
  intro F hF
  let T := fiber (traces P a j) endpoints (x,y)
  by_contra! h
  let I := (range (j+1)).filter (fun i => 0 < i ∧ i < j)
  have hb : T.card ≤ (I ×ˢ F).card * (A*A) := by
    apply cover_bound _ _ (fun z : ℕ × W => fiber T (get · z.1) z.2)
    · intro p hp; obtain ⟨hp',he⟩ := mem_fiber.mp hp
      obtain ⟨q,hq,rfl⟩ := mem_traces.mp hp'
      obtain ⟨i,hi,hij,hF'⟩ := h _ ((hw q hq).1.cut ha) (cut_inj _ (hw q hq).2 _ _ ha) he
      exact ⟨(i,_),mem_product.mpr ⟨by simp [I, hi, hij, show i < j+1 by omega],hF'⟩,mem_fiber.mpr ⟨hp,rfl⟩⟩
    · rintro ⟨i,v⟩ hz; obtain ⟨hi,_⟩ := mem_product.mp hz
      obtain ⟨_,hi,hij⟩ := mem_filter.mp hi
      apply split_bound (P := P) (a := a) (x := x) (y := y) (v := v) (i := i) _ hij.le (hc _ _ (by omega) hij) (hc _ _ (by omega) (by omega))
      · intro p hp; exact ⟨(mem_fiber.mp (mem_fiber.mp hp).1).2,(mem_fiber.mp hp).2⟩
      · intro p hp; exact (mem_fiber.mp (mem_fiber.mp hp).1).1
  have hi : I.card ≤ j+1 := (card_filter_le ..).trans_eq (card_range _)
  rw [card_product] at hb
  exact hr.not_ge (hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hi hF)))

end
end E571.Route
