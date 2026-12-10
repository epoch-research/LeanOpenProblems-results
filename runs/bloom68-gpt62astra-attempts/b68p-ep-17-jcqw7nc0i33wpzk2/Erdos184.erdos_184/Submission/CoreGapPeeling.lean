import Submission.Counting

/-!
# Finite cores and their peeling bound

The union of all minimum-degree-`k` subsets of `S` is itself such a subset,
so this describes the maximal core without making a choice of deletion order.
`peel_bound` counts the edges lost on the way to this *same* core.
-/

namespace EG184.CoreGap

noncomputable section

/-- Minimum degree `k`, always measured *inside* `A`. -/
def HasMinDegree (F : Finset Edge) (A : Finset ℕ) (k : ℕ) : Prop :=
  ∀ v ∈ A, k ≤ (N F A v).card

open Classical in
/-- The unique largest minimum-degree-`k` subset of `S`. -/
def core (S : Finset ℕ) (F : Finset Edge) (k : ℕ) : Finset ℕ :=
  (S.powerset.filter (fun A => HasMinDegree F A k)).biUnion id

variable {S A B : Finset ℕ} {F : Finset Edge} {j k v : ℕ}

theorem degree_mono (F : Finset Edge) (h : A ⊆ B) (v : ℕ) :
    (N F A v).card ≤ (N F B v).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem mem_core : v ∈ core S F k ↔ ∃ A ⊆ S, HasMinDegree F A k ∧ v ∈ A := by
  simp [core, and_assoc]

theorem core_sub (S : Finset ℕ) (F : Finset Edge) (k : ℕ) : core S F k ⊆ S := by
  intro v hv
  obtain ⟨A, hA, _, hvA⟩ := mem_core.mp hv
  exact hA hvA

theorem subset_core (hAS : A ⊆ S) (hA : HasMinDegree F A k) : A ⊆ core S F k :=
  fun _ hv => mem_core.mpr ⟨A, hAS, hA, hv⟩

theorem core_minDegree (S : Finset ℕ) (F : Finset Edge) (k : ℕ) :
    HasMinDegree F (core S F k) k := by
  intro v hv
  obtain ⟨A, hAS, hA, hvA⟩ := mem_core.mp hv
  exact (hA v hvA).trans (degree_mono F (subset_core hAS hA) v)

theorem core_antitone (S : Finset ℕ) (F : Finset Edge) (h : j ≤ k) :
    core S F k ⊆ core S F j :=
  subset_core (core_sub S F k) fun v hv => h.trans (core_minDegree S F k v hv)

/-- Otherwise adjoining `b` would make a strictly larger core at the same threshold. -/
theorem degree_outside_core {b : ℕ} (hb : b ∈ S \ core S F k) :
    (N F (core S F k) b).card < k := by
  obtain ⟨hbS, hbC⟩ := Finset.mem_sdiff.mp hb
  let C := core S F k
  have hsub : C ⊆ insert b C := Finset.subset_insert ..
  by_contra! hbdeg
  have hg : HasMinDegree F (insert b C) k := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hbdeg.trans (degree_mono F hsub v)
    · exact (core_minDegree S F k v hv).trans (degree_mono F hsub v)
  exact hbC (subset_core (Finset.insert_subset hbS (core_sub S F k)) hg (Finset.mem_insert_self ..))

/-- Every edge lost on deleting `v` is `ed v u` for some previously present neighbor `u`. -/
theorem inside_erase_bound (F : Finset Edge) (A : Finset ℕ) (v : ℕ) :
    (inside F A).card ≤ (inside F (A.erase v)).card + (N F A v).card := by
  classical
  have hsub : inside F A ⊆ inside F (A.erase v) ∪ (N F A v).image (ed v) := by
    intro e he
    obtain ⟨heF, heA⟩ := Finset.mem_filter.mp he
    by_cases hv : v ∈ e
    · obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hv
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨u, Finset.mem_filter.mpr ⟨heA _ (Sym2.mem_mk_right ..), heF⟩, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heF, fun u hu =>
        Finset.mem_erase.mpr ⟨fun e' => hv (e' ▸ hu), heA _ hu⟩⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left Finset.card_image_le _))

/-- Peel a low-degree vertex whenever the current set is larger than the maximal core.
Vertices of the core are never deleted; each deletion costs at most `k` edges. -/
theorem peel_bound (S : Finset ℕ) (F : Finset Edge) (k : ℕ) :
    (inside F S).card ≤ (inside F (core S F k)).card + (S.card - (core S F k).card) * k := by
  let C := core S F k
  have aux (A : Finset ℕ) (hCA : C ⊆ A) (hAS : A ⊆ S) :
      (inside F A).card ≤ (inside F C).card + (A.card - C.card) * k := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      by_cases hg : HasMinDegree F A k
      · have heq : A = C := Finset.Subset.antisymm (subset_core hAS hg) hCA
        simp [heq]
      · obtain ⟨v, hvA, hvdeg⟩ : ∃ v ∈ A, (N F A v).card < k := by
          simpa [HasMinDegree] using hg
        have hvC : v ∉ C := fun h => hvdeg.not_ge
          ((core_minDegree S F k v h).trans (degree_mono F hCA v))
        have hCA' : C ⊆ A.erase v := fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => hvC (h ▸ hx), hCA hx⟩
        have hi := ih _ (Finset.erase_ssubset hvA) hCA' ((Finset.erase_subset ..).trans hAS)
        have hc : A.card - C.card = ((A.erase v).card - C.card) + 1 := by
          have := Finset.card_erase_add_one hvA
          have := Finset.card_le_card hCA'
          omega
        calc
          (inside F A).card ≤ (inside F (A.erase v)).card + (N F A v).card := inside_erase_bound ..
          _ ≤ ((inside F C).card + ((A.erase v).card - C.card) * k) + k :=
            Nat.add_le_add hi hvdeg.le
          _ = (inside F C).card + (A.card - C.card) * k := by rw [hc, Nat.add_mul]; simp [Nat.add_assoc]
  exact aux S (core_sub S F k) (by rfl)

/-- The factor two comes from the two orders of the ends of a simple edge. -/
theorem two_mul_inside_le_square (hF : Valid S F) (A : Finset ℕ) :
    2 * (inside F A).card ≤ A.card ^ 2 := by
  classical
  have hsub : inside F A ⊆ A.offDiag.image Sym2.mk.uncurry := by
    rintro ⟨x, y⟩ he
    obtain ⟨heF, heA⟩ := Finset.mem_filter.mp he
    refine Finset.mem_image.mpr ⟨(x,y), Finset.mem_offDiag.mpr ⟨?_, ?_, ?_⟩, rfl⟩
    · exact heA x (Sym2.mem_mk_left ..)
    · exact heA y (Sym2.mem_mk_right ..)
    · exact fun h => (hF _ heF).1 (Sym2.mk_isDiag_iff.mpr h)
  calc
    2 * (inside F A).card ≤ 2 * (A.offDiag.image Sym2.mk.uncurry).card :=
      Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)
    _ = A.offDiag.card := Sym2.two_mul_card_image_offDiag A
    _ ≤ A.card ^ 2 := by rw [Finset.offDiag_card, pow_two]; exact Nat.sub_le ..

/-- The first core, at `p₀ = ell^8`, already contains more than `m / ell^2`
vertices (in the cross-multiplied sense, so there is no rounding loss). -/
theorem initial_core_size {ell : ℕ} (hell : 2 ≤ ell) (hF : Valid S F)
    (he : S.card^2 / ell^4 < F.card) :
    S.card < ell^2 * (core S F (S.card / ell^8)).card := by
  classical
  let m := S.card
  let k := m / ell^8
  let C := core S F k
  have hin : inside F S = F := Finset.filter_eq_self.mpr fun e heF => (hF e heF).2
  have hp : F.card ≤ (inside F C).card + m*k := by
    calc
      F.card = (inside F S).card := congrArg Finset.card hin.symm
      _ ≤ _ := (peel_bound S F k).trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right k (Nat.sub_le ..)) _)
  have hell0 : 0 < ell := by omega
  have hd : m^2 < F.card * ell^4 := (Nat.div_lt_iff_lt_mul (by positivity)).mp he
  have h2 : 2 ≤ ell^4 := hell.trans (Nat.le_self_pow (by decide) _)
  have hdiv : k * ell^8 ≤ m := Nat.div_mul_le_self ..
  change m < ell^2 * C.card
  by_contra! hsmall
  have sq := Nat.pow_le_pow_left hsmall 2
  have hlt : m^2 * (2 * ell^4) < m^2 * (2 * ell^4) := calc
    m^2 * (2 * ell^4) < (F.card * ell^4) * (2 * ell^4) :=
      Nat.mul_lt_mul_of_pos_right hd (by positivity)
    _ = (2 * F.card) * ell^8 := by ring
    _ ≤ (2 * ((inside F C).card + m*k)) * ell^8 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hp)
    _ = 2*(inside F C).card * ell^8 + 2*(m*(k*ell^8)) := by ring
    _ ≤ C.card^2 * ell^8 + 2*(m*m) := Nat.add_le_add
      (Nat.mul_le_mul_right _ (two_mul_inside_le_square hF C))
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left m hdiv))
    _ = (ell^2 * C.card)^2 * ell^4 + m^2 * 2 := by ring
    _ ≤ m^2 * ell^4 + m^2 * ell^4 :=
      Nat.add_le_add (Nat.mul_le_mul_right _ sq) (Nat.mul_le_mul_left _ h2)
    _ = m^2 * (2 * ell^4) := by ring
  exact (Nat.lt_irrefl _) hlt

/-- If the final count is smaller than multiplicative growth by `L` at every
step would imply, some consecutive counts have ratio at most `L`. -/
theorem exists_slow_step (f : ℕ → ℕ) (L j : ℕ) (last : f j < L ^ j * f 0) :
    ∃ i < j, f (i+1) ≤ L * f i := by
  by_contra! hg
  have grow (i : ℕ) (hi : i ≤ j) : L ^ i * f 0 ≤ f i := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        L ^ (i+1) * f 0 = L * (L^i * f 0) := by rw [pow_succ]; ac_rfl
        _ ≤ L * f i := Nat.mul_le_mul_left _ (ih (by omega))
        _ ≤ f (i+1) := (hg i (by omega)).le
  exact last.not_ge (grow j le_rfl)

end
end EG184.CoreGap
