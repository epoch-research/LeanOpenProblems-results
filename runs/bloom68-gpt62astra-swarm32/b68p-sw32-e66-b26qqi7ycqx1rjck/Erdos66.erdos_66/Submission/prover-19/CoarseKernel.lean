import FormalConjecturesUtil

/-! # Geometry of the visible digits of a rolling macro key -/
namespace Erdos66.Coarse
open Finset

/-- One coordinate may coalesce a whole prefix/suffix of mixed-radix digits. -/
structure Coord where
  place : ℕ
  radix : ℕ
  place_pos : 0 < place
  radix_pos : 0 < radix

def Coord.get (d : Coord) (n : ℕ) : Fin d.radix :=
  ⟨n / d.place % d.radix, Nat.mod_lt _ d.radix_pos⟩

def Allowed {r : ℕ} (t x y : Fin r) : Prop :=
  ∃ c : Fin 2, x.val + y.val + c.val ≡ t.val [MOD r]

theorem Coord.allowed_add (d : Coord) (a b : ℕ) :
    Allowed (d.get (a+b)) (d.get a) (d.get b) := by
  let c := (a % d.place + b % d.place) / d.place
  have hc : c < 2 := (Nat.div_lt_iff_lt_mul d.place_pos).2 (by
    have := Nat.mod_lt a d.place_pos; have := Nat.mod_lt b d.place_pos; omega)
  refine ⟨⟨c,hc⟩,?_⟩
  change a / d.place % d.radix + b / d.place % d.radix + c ≡
    (a+b)/d.place % d.radix [MOD d.radix]
  have e : (a+b)/d.place = a/d.place + b/d.place + c := by
    have h : a + b = (a % d.place + b % d.place) + d.place * (a/d.place + b/d.place) := by
      rw [Nat.mul_add]; have := Nat.mod_add_div a d.place; have := Nat.mod_add_div b d.place; omega
    rw [h, Nat.add_mul_div_left _ _ d.place_pos]; unfold c; omega
  simp [e,Nat.ModEq,Nat.add_mod]

universe u v w
abbrev Key {ι : Type u} (D : ι → Coord) := (i : ι) → Fin (D i).radix

def read {ι : Type u} (D : ι → Coord) (n : ℕ) : Key D := fun i => (D i).get n

/-- Tests *only* the shared visible coordinates. The coarse graph therefore contains
all fine edges simultaneously over all target completions. -/
def Edge {ι : Type u} {D : ι → Coord} (t x y : Key D) : Prop :=
  ∀ i, Allowed (t i) (x i) (y i)

theorem edge_read_add {ι : Type u} (D : ι → Coord) (a b : ℕ) :
    Edge (read D (a+b)) (read D a) (read D b) := fun i => (D i).allowed_add a b

theorem edge_symm {ι : Type u} {D : ι → Coord} {t x y : Key D} (h : Edge t x y) :
    Edge t y x := by
  intro i
  obtain ⟨c,hc⟩ := h i
  exact ⟨c, by simpa [add_comm (y i).val (x i).val] using hc⟩

open scoped Classical

/-- Number of contexts specifying the coarse graph. -/
theorem card_key {ι : Type u} [Fintype ι] (D : ι → Coord) :
    Fintype.card (Key D) = ∏ i, (D i).radix := by
  simp [Key,Fintype.card_pi]

private theorem allowed_unique {r : ℕ} {t x y y' : Fin r} {c : Fin 2}
    (h : x.val + y.val + c.val ≡ t.val [MOD r])
    (h' : x.val + y'.val + c.val ≡ t.val [MOD r]) : y = y' := by
  have hs := Nat.ModEq.add_right_cancel' c.val (h.trans h'.symm)
  exact Fin.ext ((Nat.ModEq.add_left_cancel' x.val hs).eq_of_lt_of_lt y.isLt y'.isLt)

/-- For a fixed left key, each shared visible digit costs at most one carry bit.
`V` can be any subspace of the candidate keys. `tag` encodes the additional digits
visible on the right only. No common *variable* digit radix enters the bound. -/
theorem degree_le {ι : Type u} [Fintype ι] {D : ι → Coord}
    {V : Type v} [Fintype V] {T : Type w} [Fintype T]
    (shared : V → Key D) (tag : V → T)
    (hinj : Function.Injective (fun v => (shared v, tag v))) (t x : Key D) :
    Fintype.card {v : V // Edge t x (shared v)} ≤ 2 ^ Fintype.card ι * Fintype.card T := by
  classical
  let enc (v : {v : V // Edge t x (shared v)}) : (ι → Fin 2) × T :=
    (fun i => (v.2 i).choose, tag v.1)
  have h : Function.Injective enc := by
    intro v z eq
    have htag : tag v.1 = tag z.1 := congrArg Prod.snd eq
    have hshare : shared v.1 = shared z.1 := by
      funext i
      have hc : (v.2 i).choose = (z.2 i).choose := congrFun (congrArg Prod.fst eq) i
      exact allowed_unique (v.2 i).choose_spec (hc.symm ▸ (z.2 i).choose_spec)
    exact Subtype.ext (hinj (Prod.ext hshare htag))
  simpa using Fintype.card_le_of_injective enc h

theorem degree_digits_le {ι : Type u} [Fintype ι] {D : ι → Coord}
    {κ : Type v} [Fintype κ] (E : κ → Coord) (t x : Key D) :
    Fintype.card {v : Key D × Key E // Edge t x v.1} ≤
      2 ^ Fintype.card ι * ∏ j, (E j).radix := by
  rw [← card_key E]
  exact degree_le Prod.fst Prod.snd (fun _ _ h => h) t x

/-- If both macro keys coincide, each visible coordinate is determined by an
incoming carry and a quotient bit. This is independent of the actual radix. -/
theorem diagonal_le {ι : Type u} [Fintype ι] {D : ι → Coord}
    {V : Type v} [Fintype V] (key : V → Key D) (hinj : Function.Injective key) (t : Key D) :
    Fintype.card {v : V // Edge t (key v) (key v)} ≤ 4 ^ Fintype.card ι := by
  classical
  let dom := {v : V // Edge t (key v) (key v)}
  let r (i : ι) := (D i).radix
  let c (v : dom) (i : ι) := (v.2 i).choose
  let s (v : dom) (i : ι) := (key v.1 i).val + (key v.1 i).val + (c v i).val
  have hd (v : dom) (i : ι) : s v i / r i < 2 := by
    apply (Nat.div_lt_iff_lt_mul (D i).radix_pos).2
    have ht := (key v.1 i).isLt
    have hc := (c v i).isLt
    dsimp [s, r]; omega
  let enc (v : dom) (i : ι) : Fin 2 × Fin 2 := (c v i, ⟨s v i / r i, hd v i⟩)
  have h : Function.Injective enc := by
    intro v z eq
    apply Subtype.ext; apply hinj; funext i; apply Fin.ext
    have eq' := congrFun eq i
    have hc : c v i = c z i := congrArg Prod.fst eq'
    have hd' : s v i / r i = s z i / r i := congrArg (fun a : Fin 2 × Fin 2 => a.2.val) eq'
    have hm : s v i % r i = s z i % r i := ((v.2 i).choose_spec.trans (z.2 i).choose_spec.symm)
    have hs : s v i = s z i := by
      calc s v i = s v i % r i + r i * (s v i / r i) := (Nat.mod_add_div _ _).symm
           _ = s z i := by rw [hm, hd', Nat.mod_add_div]
    dsimp only [s] at hs
    rw [hc] at hs
    omega
  simpa [dom,Fintype.card_fun] using Fintype.card_le_of_injective enc h

/-- Restricting endpoints or enforcing fine data only removes coarse neighbors. -/
theorem degree_finset_le {ι : Type u} [Fintype ι] {D : ι → Coord}
    {V : Type v} [Fintype V] {T : Type w} [Fintype T]
    (shared : V → Key D) (tag : V → T)
    (hinj : Function.Injective (fun v => (shared v, tag v))) (t x : Key D)
    (s : Finset V) (hs : ∀ v ∈ s, Edge t x (shared v)) :
    s.card ≤ 2 ^ Fintype.card ι * Fintype.card T := by
  classical
  calc s.card = Fintype.card ↥s := (Fintype.card_coe s).symm
       _ ≤ Fintype.card {v : V // Edge t x (shared v)} := Fintype.card_le_of_injective
         (fun v : s => (⟨v.1, hs v.1 v.2⟩ : {v : V // Edge t x (shared v)}))
         (fun u v eq => Subtype.ext (congrArg (fun z : {v : V // Edge t x (shared v)} => z.1) eq))
       _ ≤ _ := degree_le shared tag hinj t x

end Erdos66.Coarse
