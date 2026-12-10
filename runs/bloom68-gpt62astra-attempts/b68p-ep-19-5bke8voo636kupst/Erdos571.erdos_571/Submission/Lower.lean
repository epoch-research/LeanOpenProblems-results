import Submission.PowerLowerKernel
import Submission.API

/-! # Extremal lower bound from a packing of labeled petals -/

namespace TuranReal

open SimpleGraph Finset

/-- Encode a point of an oriented relation as an unordered edge. The tags recover the order. -/
private def tagEdge {X : Type} : (X × X) ↪ Sym2 (Bool × X) where
  toFun z := s((false, z.1), (true, z.2))
  inj' := by
    intro x y h
    rcases Sym2.eq_iff.mp h with ⟨hl, hr⟩ | ⟨hl, -⟩
    · exact Prod.ext (congrArg (fun p : Bool × X ↦ p.2) hl) (congrArg (fun p : Bool × X ↦ p.2) hr)
    · exact Bool.false_ne_true (congrArg Prod.fst hl) |>.elim

private def taggedGraph {X : Type} (R : X × X → Prop) : SimpleGraph (Bool × X) :=
  fromRel fun u v ↦ ∃ z, R z ∧ (false, z.1) = u ∧ (true, z.2) = v

private theorem tagged_adj {X : Type} {R : X × X → Prop} {u v : Bool × X} :
    (taggedGraph R).Adj u v ↔ ∃ z, R z ∧ tagEdge z = s(u, v) := by
  constructor
  · rintro ⟨_, ⟨z, hz, rfl, rfl⟩ | ⟨z, hz, rfl, rfl⟩⟩
    · exact ⟨z, hz, rfl⟩
    · exact ⟨z, hz, Sym2.eq_swap⟩
  · rintro ⟨z, hz, he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by simp, Or.inl ⟨z, hz, rfl, rfl⟩⟩
    · exact ⟨by simp, Or.inr ⟨z, hz, rfl, rfl⟩⟩

private theorem tagged_edge_count {X : Type} [Fintype X] (R : X × X → Prop) [DecidablePred R]
    [Fintype (taggedGraph R).edgeSet] :
    (taggedGraph R).edgeFinset.card = (univ.filter R).card := by
  classical
  suffices h : (taggedGraph R).edgeFinset = (univ.filter R).map tagEdge by rw [h, card_map]
  ext e
  induction e using Sym2.ind with | h u v =>
    simp only [mem_edgeFinset, mem_edgeSet, tagged_adj, mem_map, mem_filter_univ]

private theorem src_ne_dst (F : Shape) (e d : F.E) : F.src e ≠ F.dst d := by
  intro h
  have hh := congrArg F.side h
  simp [F.src_side, F.dst_side] at hh

/-- Each scalar of the edge point can be read at one of its two endpoints, whichever way
    the edge runs in the copy. -/
private theorem tagEdge_coord {b : ℕ} {K : Type} {z : (Fin b → K) × (Fin b → K)}
    {v w : Bool × (Fin b → K)} (hz : tagEdge z = s(v, w)) (j : Fin b ⊕ Fin b) :
    ∃ l, Sum.elim z.1 z.2 j = v.2 l ∨ Sum.elim z.1 z.2 j = w.2 l := by
  rcases Sym2.eq_iff.mp hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases j with
    | inl l => exact ⟨l, Or.inl rfl⟩
    | inr l => exact ⟨l, Or.inr rfl⟩
  · cases j with
    | inl l => exact ⟨l, Or.inr rfl⟩
    | inr l => exact ⟨l, Or.inl rfl⟩

/-- A copy in the selected color class would give all the arrays of the certificate.
    Only the flower's specified edges and vertices are used. -/
private theorem free_of_power_bound {K : Type} {r a b t H : ℕ} (F : Shape)
    (P : Flower F r a b t) (ha : 0 < a) (ht : 2 * H ^ b < t)
    (col : ((Fin b ⊕ Fin b) → K) → Fin a → K) (y : Fin a → K)
    (bound : ∀ (root : Fin r → Fin b → K) (v : Fin t → Fin a → Fin b → K)
        (edge : Fin t × Fin b → (Fin b ⊕ Fin b) → K),
      Function.Injective edge → (∀ e, col (edge e) = y) →
      (∀ i e j, (∃ u l, edge (i,e) j = root u l) ∨ ∃ u l, edge (i,e) j = v i u l) →
      ∀ (u : Fin a) (side : Fin t → Bool), Function.Injective (fun i ↦ (side i, v i u)) →
      t ≤ 2 * H ^ b) :
    (shapeGraph F).Free (taggedGraph (fun z ↦ col (Sum.elim z.1 z.2) = y)) := by
  classical
  rintro ⟨f⟩
  let src (x : Fin t × Fin b) := F.src (P.edges x)
  let dst (x : Fin t × Fin b) := F.dst (P.edges x)
  have hAdj (x) : (shapeGraph F).Adj (src x) (dst x) :=
    ⟨src_ne_dst F _ _, Or.inl ⟨P.edges x, rfl, rfl⟩⟩
  choose z hcol hpair using fun x ↦ tagged_adj.mp (f.toHom.map_adj (hAdj x))
  let edge (x : Fin t × Fin b) := Sum.elim (z x).1 (z x).2
  have hinj : Function.Injective edge := by
    intro x x' h
    have hz : z x = z x' := Prod.ext (funext fun l ↦ congrFun h (.inl l))
      (funext fun l ↦ congrFun h (.inr l))
    have he := (hpair x).symm.trans ((congrArg tagEdge hz).trans (hpair x'))
    rcases Sym2.eq_iff.mp he with ⟨hl, hr⟩ | ⟨hl, -⟩
    · exact P.distinct (Prod.ext (f.injective hl) (f.injective hr))
    · exact (src_ne_dst F _ _ (f.injective hl)).elim
  let root (u : Fin r) := (f (P.roots u)).2
  let v (i : Fin t) (u : Fin a) := (f (P.petals (i,u))).2
  have slot (i : Fin t) (w : F.V) (l : Fin b)
      (hw : (∃ u, w = P.roots u) ∨ ∃ u, w = P.petals (i,u)) :
      (∃ u l', (f w).2 l = root u l') ∨ ∃ u l', (f w).2 l = v i u l' := by
    rcases hw with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact Or.inl ⟨u, l, rfl⟩
    · exact Or.inr ⟨u, l, rfl⟩
  have localSlot (i e j) : (∃ u l, edge (i,e) j = root u l) ∨
      ∃ u l, edge (i,e) j = v i u l := by
    obtain ⟨l, hl | hl⟩ := tagEdge_coord (hpair (i,e)) j
    · change edge (i,e) j = (f (src (i,e))).2 l at hl
      rw [hl]
      exact slot i _ l (P.local_src i e)
    · change edge (i,e) j = (f (dst (i,e))).2 l at hl
      rw [hl]
      exact slot i _ l (P.local_dst i e)
  let u : Fin a := ⟨0, ha⟩
  apply ht.not_ge (bound root v edge hinj hcol localSlot u (fun i ↦ (f (P.petals (i,u))).1) ?_)
  intro i j hij
  exact congrArg Prod.fst (P.petals.injective (f.injective hij))

/-- Padding by isolates does not create a copy once the old host has enough vertices.
    Extend the inverse placement on the vertices in the old host to an injection on all
    pattern vertices: a permutation aligns an arbitrary injection with that placement. -/
private theorem free_map_of_card_le {A V W : Type} [Fintype A] [Fintype V]
    {J : SimpleGraph A} {G : SimpleGraph V} (e : V ↪ W)
    (hcard : Fintype.card A ≤ Fintype.card V) (hfree : J.Free G) : J.Free (G.map e) := by
  classical
  rintro ⟨f⟩
  obtain ⟨base⟩ := Function.Embedding.nonempty_of_card_le hcard
  let S := {x : A // f x ∈ Set.range e}
  let pull (s : S) : V := s.property.choose
  have hpull (s : S) : e (pull s) = f s.val := s.property.choose_spec
  have hinj : Function.Injective pull := by
    intro s t h
    exact Subtype.ext (f.injective ((hpull s).symm.trans ((congrArg e h).trans (hpull t))))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun s : S ↦ base s.val) pull
    (base.injective.comp Subtype.val_injective) hinj
  have agree (x : A) (v : V) (hv : e v = f x) : σ (base x) = v := by
    let s : S := ⟨x, v, hv⟩
    exact (hσ s).trans (e.injective ((hpull s).trans hv.symm))
  apply hfree
  refine ⟨Hom.toCopy (⟨fun x ↦ σ (base x), ?_⟩ : J →g G) (σ.injective.comp base.injective)⟩
  intro x y hxy
  obtain ⟨v, w, hvw, hv, hw⟩ := (map_adj e G ..).mp (f.toHom.map_adj hxy)
  rwa [agree x v hv, agree y w hw]

private theorem extremal_mono_after_card {A : Type} [Fintype A] (J : SimpleGraph A)
    {m n : ℕ} (hcard : Fintype.card A ≤ m) (hmn : m ≤ n) :
    extremalNumber m J ≤ extremalNumber n J := by
  classical
  rw [← Fintype.card_fin m, extremalNumber_le_iff]
  intro G _ hfree
  let e := Fin.castLEEmb hmn
  have hf := free_map_of_card_le e (by simpa only [Fintype.card_fin] using hcard) hfree
  calc
    _ = (G.map e).edgeFinset.card := by
      convert! (card_edgeFinset_map e G).symm
    _ ≤ _ := by simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hf

/-- The order comparison `n ≤ B q^b` costs only the constant `B^(2-a/b)`. -/
private theorem compare_scale {a b n B q : ℕ} (hab : a ≤ b) (hb : 0 < b) (hn : n ≤ B * q^b) :
    (n : ℝ) ^ (2 - (a : ℝ) / b) ≤
      (B : ℝ) ^ (2 - (a : ℝ) / b) * (q : ℝ) ^ (2*b-a) := by
  let α : ℝ := 2 - (a : ℝ) / b
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hα : 0 ≤ α := by
    have h : (a : ℝ) / b ≤ 1 := (div_le_one hb').mpr (by exact_mod_cast hab)
    dsimp [α]; linarith
  have he : (b : ℝ) * α = ((2*b-a : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : a ≤ 2*b)]
    push_cast
    dsimp [α]; field_simp
  calc
    (n : ℝ)^α ≤ ((B : ℝ) * (q : ℝ)^b)^α :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) hα
    _ = (B : ℝ)^α * ((q : ℝ)^b)^α := Real.mul_rpow (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_natCast_mul (Nat.cast_nonneg q), he, Real.rpow_natCast]

/-- Uniformly in the shape, a sufficiently large labeled flower has extremal number
    `Ω(n^(2-a/b))`. The order at which the bound starts may depend on the shape. -/
theorem flower_lower (r a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : 0 < b) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ F : Shape, Flower F r a b t →
      Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ) ^ (2 - (a : ℝ) / b))
        (fun n : ℕ ↦ (extremalNumber n (shapeGraph F) : ℝ)) := by
  classical
  obtain ⟨p, hsize, hp⟩ := Nat.exists_infinite_primes (((b*r+a+2)*b)^2 + 1)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨H, hH⟩ := PowerLowerKernel.dense_power_certificate (ZMod p) r a b (by omega)
    (by rw [ZMod.card]; omega)
  refine ⟨2 * H ^ b + 1, ?_⟩
  intro t ht F P
  let h₀ := H + Fintype.card F.V + 1
  let B := 2 * p^b
  let α : ℝ := 2 - (a : ℝ) / b
  refine Asymptotics.isBigO_iff.mpr ⟨(B : ℝ)^α, Filter.eventually_atTop.mpr ⟨2*(p^h₀)^b, ?_⟩⟩
  intro n hn
  obtain ⟨h, hh, hsmall, hlarge⟩ := PowerLowerKernel.all_orders_scale p b h₀ n hp.one_lt hb hn
  have hq : h < p^h := Nat.lt_pow_self hp.one_lt
  have hF : Fintype.card F.V ≤ 2*(p^h)^b := by
    have := Nat.le_self_pow hb.ne' (p^h)
    dsimp [h₀] at hh; omega
  let K := GaloisField p h
  let : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = p^h := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p h (by dsimp [h₀] at hh; omega)
  obtain ⟨col, y, hdense, hbound⟩ := hH K (by rw [hK]; dsimp [h₀] at hh; omega)
  let R (z : (Fin b → K) × (Fin b → K)) := col (Sum.elim z.1 z.2) = y
  have hf : (shapeGraph F).Free (taggedGraph R) :=
    free_of_power_bound F P ha (by omega : 2 * H^b < t) col y (hbound t)
  have hedges : (p^h)^(2*b-a) ≤ extremalNumber n (shapeGraph F) := calc
    (p^h)^(2*b-a) = Fintype.card K ^ (2*b-a) := by rw [hK]
    _ ≤ (univ.filter R).card := hdense
    _ = (taggedGraph R).edgeFinset.card := (tagged_edge_count R).symm
    _ ≤ extremalNumber (2*(p^h)^b) (shapeGraph F) := by
      simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin, hK]
        using card_edgeFinset_le_extremalNumber hf
    _ ≤ _ := extremal_mono_after_card _ hF hsmall
  change ‖(n : ℝ)^α‖ ≤ (B : ℝ)^α * ‖(extremalNumber n (shapeGraph F) : ℝ)‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (compare_scale (B := B) (q := p^h) hab hb hlarge.le).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hedges) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end TuranReal
