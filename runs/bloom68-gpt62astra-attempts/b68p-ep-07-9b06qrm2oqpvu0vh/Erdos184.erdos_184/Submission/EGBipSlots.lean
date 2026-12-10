import Submission.EGBase

/-!
# Slots in the ordered incidence lists

A slot contains the two darts in positions `2*j` and `2*j+1` of a vertex's
incidence list. Hall's theorem selects one outgoing dart in every slot and
on every edge simultaneously.
-/

namespace EG.Bip

open Function Finset

variable {K V : Type*}

def flip (h : K × Bool) : K × Bool := (h.1, !h.2)

def edge (pt : K × Bool → V) (e : K) : Sym2 V := s(pt (e,false), pt (e,true))

theorem edge_at (pt : K × Bool → V) (h : K × Bool) : s(pt h, pt (flip h)) = edge pt h.1 := by
  obtain ⟨e,b⟩ := h
  cases b
  · rfl
  · exact Sym2.eq_swap

abbrev Slots (d : V → ℕ) := (v : V) × Fin (d v)

/-- Enumerate the darts at each vertex in increasing order of opposite endpoint. -/
theorem make_slots [LinearOrder V] [Fintype K] (pt : K × Bool → V)
    (inj : Injective (edge pt)) (hn : ∀ e, pt (e,false) ≠ pt (e,true))
    (hev : ∀ v, Even (Fintype.card {h // pt h = v})) :
    ∃ (d : V → ℕ) (m : Slots d × Bool ≃ K × Bool),
      (∀ s b, pt (m (s,b)) = s.1) ∧
      (∀ v (i j : Fin (d v)), i < j → ∀ b c,
        pt (flip (m (⟨v,i⟩,b))) < pt (flip (m (⟨v,j⟩,c)))) := by
  classical
  let F (v : V) := {h // pt h = v}
  let nb (v : V) (h : F v) := pt (flip h.val)
  have uniq (v : V) : Injective (nb v) := by
    intro h h' he
    have hc : pt h.val = pt h'.val := h.property.trans h'.property.symm
    have hb : pt (flip h.val) = pt (flip h'.val) := he
    have ee : h.val.1 = h'.val.1 := inj (by rw [← edge_at pt h.val, ← edge_at pt h'.val, hc, hb])
    apply Subtype.ext
    obtain ⟨⟨x,b⟩, hx⟩ := h
    obtain ⟨⟨y,c⟩, hy⟩ := h'
    change x = y at ee; subst y
    cases b <;> cases c
    · rfl
    · exact (hn x hc).elim
    · exact (hn x hc.symm).elim
    · rfl
  let ord (v : V) : LinearOrder (F v) := LinearOrder.lift' (nb v) (uniq v)
  choose d hd using hev
  have cardF (v : V) : Fintype.card (F v) = d v * 2 := by simpa [F, mul_two] using hd v
  let enum (v : V) : Fin (d v * 2) ≃ F v :=
    letI := ord v
    (Fintype.orderIsoFinOfCardEq (F v) (cardF v)).toEquiv
  have rising (v : V) : StrictMono (nb v ∘ enum v) := by
    let := ord v
    exact (Fintype.orderIsoFinOfCardEq (F v) (cardF v)).strictMono
  let idx (v : V) : Fin (d v) × Bool ≃ Fin (d v * 2) :=
    ((Equiv.refl _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  let m : Slots d × Bool ≃ K × Bool :=
    ((Equiv.sigmaProdDistrib (fun v ↦ Fin (d v)) Bool).trans
      (Equiv.sigmaCongrRight fun v ↦ (idx v).trans (enum v))).trans (Equiv.sigmaFiberEquiv pt)
  refine ⟨d, m, fun s b ↦ (enum s.1 (idx s.1 (s.2,b))).property, ?_⟩
  intro v i j hij b c
  apply rising v (a := idx v (i,b)) (b := idx v (j,c))
  change (finTwoEquiv.symm b).val + 2*i.val < (finTwoEquiv.symm c).val + 2*j.val
  have := (finTwoEquiv.symm b).isLt
  change i.val < j.val at hij
  omega

/-- Select a bit at each slot so that the chosen first projections (edge indices) are bijective.
The other bits are also bijective, and correspond to the opposite darts. -/
theorem orient_slots {S : Type*} [Fintype S] [Fintype K] (m : S × Bool ≃ K × Bool) :
    ∃ (c : S → Bool) (out inc : S ≃ K) (dir : K → Bool),
      (∀ s, m (s,c s) = (out s, dir (out s))) ∧
      (∀ s, m (s,!c s) = (inc s, !dir (inc s))) := by
  classical
  have card : Fintype.card S = Fintype.card K := by
    have hh := Fintype.card_congr m
    simp only [Fintype.card_prod, Fintype.card_bool] at hh
    omega
  let adj (s : S) := univ.image fun b : Bool ↦ (m (s,b)).1
  have hall (T : Finset S) : T.card ≤ (T.biUnion adj).card := by
    let L := T ×ˢ (univ : Finset Bool)
    let R := T.biUnion adj ×ˢ (univ : Finset Bool)
    have mapsto : Set.MapsTo m L R := by
      rintro ⟨s,b⟩ hs
      have hs' : s ∈ T := (mem_product.mp hs).1
      exact mem_product.mpr ⟨mem_biUnion.mpr ⟨s, hs', mem_image_of_mem _ (mem_univ b)⟩, mem_univ _⟩
    have hh := card_le_card_of_injOn m mapsto m.injective.injOn
    simp [L,R,card_product] at hh
    omega
  obtain ⟨f, hf, hfadj⟩ := (all_card_le_biUnion_card_iff_existsInjective' adj).mp hall
  have bits (s : S) : ∃ b, (m (s,b)).1 = f s := by
    obtain ⟨b, -, hb⟩ := mem_image.mp (hfadj s)
    exact ⟨b,hb⟩
  choose c hc using bits
  let out := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,card⟩)
  let dir (e : K) := (m (out.symm e,c (out.symm e))).2
  have hout (s : S) : m (s,c s) = (out s,dir (out s)) := by
    apply Prod.ext
    · exact hc s
    · simp [dir]
  let g (s : S) := (m (s,!c s)).1
  have opp (s : S) : (m (s,!c s)).2 ≠ dir (g s) := by
    intro he
    have hh : m (s,!c s) = m (out.symm (g s), c (out.symm (g s))) := by
      rw [hout, out.apply_symm_apply]; exact Prod.ext rfl he
    have h := m.injective hh
    have hfst := congrArg Prod.fst h
    have hsnd := congrArg Prod.snd h
    change s = out.symm (g s) at hfst
    change (!c s) = c (out.symm (g s)) at hsnd
    simp [← hfst] at hsnd
  have hg : Injective g := by
    intro s t he
    have h1 := opp s
    have h2 := opp t
    rw [he] at h1
    have hsnd : (m (s,!c s)).2 = (m (t,!c t)).2 := by
      revert h1 h2
      cases (m (s,!c s)).2 <;> cases (m (t,!c t)).2 <;> cases dir (g t) <;> decide
    exact congrArg Prod.fst (m.injective (Prod.ext he hsnd))
  let inc := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,card⟩)
  refine ⟨c,out,inc,dir,hout,fun s ↦ Prod.ext rfl ?_⟩
  change (m (s,!c s)).2 = !dir (g s)
  have hh := opp s
  revert hh; cases (m (s,!c s)).2 <;> cases dir (g s) <;> decide

end EG.Bip
