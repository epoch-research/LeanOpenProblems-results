import Submission.EG.Interface

/-! Turn the ordered pairs of each path's terminals into requests at a single bank. -/

open SimpleGraph Finset
open scoped Classical
namespace Research184.Route

variable {V : Type*} {k : ℕ}

/-- The local part of each path's supply; different paths get disjoint subgraphs. -/
structure BankLinks (G : SimpleGraph V) (U : Finset V) (A : Fin k → Finset V)
    (H : Fin k → SimpleGraph V) : Prop where
  le : ∀ p, H p ≤ G
  reach : ∀ p, ∀ a ∈ A p, ∀ b ∈ A p, (H p).Reachable a b
  support : ∀ p a b, (H p).Adj a b →
    (a ∈ U ∨ b ∈ U) ∧ a ∈ A p ∪ U ∧ b ∈ A p ∪ U
  disj : ∀ p r, p ≠ r → Disjoint (H p) (H r)

/-- Bounds for the complete ordered-pair request list. Only paths incident to `v`
contribute to its load, each in at most one row and one column of its square. -/
private theorem request_bounds (A : Fin k → Finset V) (d l : ℕ)
    (hcard : ∀ p, (A p).card ≤ d) (hload : ∀ v, (univ.filter (fun p => v ∈ A p)).card ≤ l) :
    let R : Finset (Σ _ : Fin k, V × V) := univ.sigma fun p => A p ×ˢ A p
    R.card ≤ k*d*d ∧ ∀ v, (R.filter fun r => r.2.1 = v ∨ r.2.2 = v).card ≤ l*(2*d) := by
  classical
  intro R
  constructor
  · calc
      R.card = ∑ p, (A p).card * (A p).card := by simp [R]
      _ ≤ ∑ _p : Fin k, d*d := sum_le_sum fun p _ => Nat.mul_le_mul (hcard p) (hcard p)
      _ = _ := by simp [Nat.mul_assoc]
  · intro v
    let S := univ.filter (fun p => v ∈ A p)
    let W (p : Fin k) : Finset (V × V) := ({v} ×ˢ A p) ∪ (A p ×ˢ {v})
    have sub : (R.filter fun r => r.2.1 = v ∨ r.2.2 = v) ⊆ S.sigma W := by
      rintro ⟨p, a, b⟩ h
      obtain ⟨hr, hv⟩ := mem_filter.mp h
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_sigma.mp hr).2
      change a = v ∨ b = v at hv
      rcases hv with rfl | rfl
      · exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, ha⟩,
          mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _, hb⟩)⟩
      · exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hb⟩,
          mem_union_right _ (mem_product.mpr ⟨ha, mem_singleton_self _⟩)⟩
    have row (p : Fin k) : (W p).card ≤ 2*d := calc
      _ ≤ ({v} ×ˢ A p).card + (A p ×ˢ {v}).card := card_union_le ..
      _ ≤ 2*d := by simpa [two_mul] using Nat.add_le_add (hcard p) (hcard p)
    calc
      _ ≤ (S.sigma W).card := card_le_card sub
      _ = ∑ p ∈ S, (W p).card := card_sigma ..
      _ ≤ ∑ _p ∈ S, 2*d := sum_le_sum fun p _ => row p
      _ = S.card * (2*d) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (hload v)

/-- Reindex the finite request list by `Fin R.card`, switch it, then group the
resulting supplies by the original path index. -/
theorem switch_terminals {G : SimpleGraph V} {C U : Finset V} (A : Fin k → Finset V)
    {d l n b : ℕ} (hsub : ∀ p, A p ⊆ C \ U) (hcard : ∀ p, (A p).card ≤ d)
    (hload : ∀ v, (univ.filter (fun p => v ∈ A p)).card ≤ l)
    (hn : k*d*d ≤ n) (hb : l*(2*d) ≤ b) (hs : CanSwitch G C U n b) :
    ∃ H, BankLinks G U A H := by
  classical
  let R : Finset (Σ _ : Fin k, V × V) := univ.sigma fun p => A p ×ˢ A p
  have bounds := request_bounds A d l hcard hload
  let e := R.equivFin
  let key (r : Fin R.card) := (e.symm r).val
  have hkey (r) : key r ∈ R := (e.symm r).property
  have ports (r) : (key r).2.1 ∈ C \ U ∧ (key r).2.2 ∈ C \ U := by
    obtain ⟨ha, hb⟩ := mem_product.mp (mem_sigma.mp (hkey r)).2
    exact ⟨hsub _ ha, hsub _ hb⟩
  have load (v : V) : (univ.filter fun r => (key r).2.1 = v ∨ (key r).2.2 = v).card ≤ b := by
    refine le_trans ?_ ((bounds.2 v).trans hb)
    apply card_le_card_of_injOn key
    · intro r hr
      exact mem_filter.mpr ⟨hkey r, (mem_filter.mp hr).2⟩
    · intro r _ s _ h
      exact e.symm.injective (Subtype.ext h)
  obtain ⟨K, hK, hD⟩ := hs R.card (fun r => (key r).2.1) (fun r => (key r).2.2)
    (bounds.1.trans hn) ports load
  let idx (p : Fin k) (a b : A p) : Fin R.card :=
    e ⟨⟨p,(a.val,b.val)⟩, mem_sigma.mpr ⟨mem_univ _, mem_product.mpr ⟨a.property,b.property⟩⟩⟩
  have key_idx (p : Fin k) (a b : A p) : key (idx p a b) = ⟨p,(a.val,b.val)⟩ := by simp [key, idx]
  have spec (p : Fin k) (a b : A p) :
      K (idx p a b) ≤ G ∧ (K (idx p a b)).Reachable a b ∧
      ∀ x y, (K (idx p a b)).Adj x y → (x ∈ U ∨ y ∈ U) ∧
        x ∈ insert a.val (insert b.val U) ∧ y ∈ insert a.val (insert b.val U) := by
    simpa only [key_idx] using hK (idx p a b)
  let H (p : Fin k) := ⨆ (a : A p) (b : A p), K (idx p a b)
  have sub (p : Fin k) (a b : A p) : K (idx p a b) ≤ H p :=
    le_iSup_of_le a (le_iSup (fun b : A p => K (idx p a b)) b)
  have adj {p x y} (h : (H p).Adj x y) : ∃ a b : A p, (K (idx p a b)).Adj x y := by
    simpa only [H, iSup_adj] using h
  refine ⟨H, ⟨fun p => iSup_le fun a => iSup_le fun b => (spec p a b).1, ?_, ?_, ?_⟩⟩
  · intro p a ha b hb
    exact Reachable.mono (sub p ⟨_,ha⟩ ⟨_,hb⟩) (spec p ⟨_,ha⟩ ⟨_,hb⟩).2.1
  · intro p x y h
    obtain ⟨a, b, hab⟩ := adj h
    obtain ⟨hu,hx,hy⟩ := (spec p a b).2.2 x y hab
    have hsupp : insert a.val (insert b.val U) ⊆ A p ∪ U := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_union_left _ a.property
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_union_left _ b.property
      · exact mem_union_right _ hz
    exact ⟨hu, hsupp hx, hsupp hy⟩
  · intro p r hpr
    apply SimpleGraph.disjoint_left.mpr
    intro x y hp hr
    obtain ⟨a,b,hab⟩ := adj hp
    obtain ⟨c,d,hcd⟩ := adj hr
    have hne : idx p a b ≠ idx r c d := by
      intro he
      exact hpr (by simpa only [key_idx] using congrArg (fun u => (key u).1) he)
    exact SimpleGraph.disjoint_left.mp (hD _ _ hne) x y hab hcd

end Research184.Route
