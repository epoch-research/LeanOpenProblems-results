import FormalConjecturesUtil

/-!
# Diffuse marked limits on ragged finite rows

All counts below count marked events, not vertex pairs. A positive-return
ultrafilter remembers both the original row parameter and every positive
intersection of finitely many marked tests. Uniform pair loads force the
static coordinate to avoid every prediction using just one endpoint label.
-/
noncomputable section
open Filter Finset Function
open scoped Classical
namespace Erdos104.MarkRows

/-- Project a genuine marked event onto one role, retaining its row index. -/
def proj {E L : ℕ→Type*} (p : ∀n, E n → L n) (m : Sigma E) : Sigma L :=
  ⟨m.1,p m.1 m.2⟩

/-- Number of tested true marks in one row. -/
def count (E : ℕ → Type*) [∀ n, Fintype (E n)] (P : Sigma E → Prop) (n : ℕ) : ℕ :=
  open Classical in ((univ : Finset (E n)).filter fun e => P ⟨n,e⟩).card

/-- Every mark-generic event reappears with positive quadratic density on
arbitrarily large *original* rows. No uniform denominator across events. -/
def Returns {E : ℕ → Type*} [∀ n, Fintype (E n)] (w : ℕ → ℕ) (V : Ultrafilter (Sigma E)) : Prop :=
  ∀ P : Sigma E → Prop, (∀ᶠ m in V, P m) → ∃ J : ℕ, ∃ᶠ n in atTop, w n ^ 2 ≤ J * count E P n

section Limit
variable {E : ℕ → Type*} [∀ n, Fintype (E n)] {w : ℕ → ℕ} {V : Ultrafilter (Sigma E)}

/-- A positive-return ultrafilter ignores every event with only linearly many
instances. -/
theorem Returns.not_linear (h : Returns w V) (hw : Tendsto w atTop atTop) {C : ℕ}
    (P : Sigma E → Prop) (cap : ∀ᶠ n in atTop, count E P n ≤ C * w n) :
    ∀ᶠ m in V, ¬ P m := by
  by_contra hp
  have hp' : ∀ᶠ m in V, P m := (Ultrafilter.eventually_not.not_left.mp hp)
  obtain ⟨J,hJ⟩ := h P hp'
  have large := (tendsto_atTop.mp hw (J*C+1))
  obtain ⟨n,hn,hcap,hcomp⟩ := (hJ.and_eventually (cap.and large)).exists
  have hle := hn.trans (Nat.mul_le_mul_left J hcap)
  rw [pow_two, ← Nat.mul_assoc] at hle
  have : 0<w n := by omega
  exact (Nat.le_of_mul_le_mul_right hle this).not_gt (by omega)

/-- Projection remembers arbitrarily large row widths, also after passing to
any unary label ultrafilter. -/
theorem Returns.tendsto_row (h : Returns w V) (hw : Tendsto w atTop atTop) :
    Tendsto Sigma.fst (V : Filter (Sigma E)) atTop := by
  refine tendsto_atTop.mpr (fun b => ?_)
  have hh := h.not_linear hw (C:=0) (fun e => e.1 < b) (by
    filter_upwards [eventually_ge_atTop b] with n hn
    simp [count, not_lt.mpr hn])
  simpa only [not_lt] using hh

/-- The actual joint-to-unary pushforward is used, not a new independently
chosen ultrafilter on sites. -/
theorem Returns.tendsto_unary_row (h : Returns w V) (hw : Tendsto w atTop atTop)
    {L : ℕ → Type*} (p : ∀n, E n → L n) :
    Tendsto Sigma.fst (V.map (proj p) : Filter (Sigma L)) atTop := by
  simpa only [Ultrafilter.coe_map, Filter.Tendsto, Filter.map_map, Function.comp_def, proj] using h.tendsto_row hw

end Limit

section Finite
variable {E L A X : Type*}

/-- Pair load along one specific subfamily. -/
def Capped (s : Finset E) (a : E → A) (p : E → L) (K : ℕ) : Prop :=
  open Classical in ∀ x i, (s.filter fun e => a e = x ∧ p e = i).card ≤ K

theorem Capped.mono {s t : Finset E} {a : E→A} {p : E→L} {K : ℕ}
    (h : Capped t a p K) (hst : s ⊆ t) : Capped s a p K := by
  classical
  exact fun _ _ => (card_le_card <| filter_subset_filter _ hst).trans (h _ _)

/-- One predicted coordinate value per active unary label, with arbitrarily
many repeated mark occurrences. Only genuine observed pairs enter the bound. -/
theorem Capped.predictions {s : Finset E} {a : E→A} {p : E→L} {K : ℕ}
    (h : Capped s a p K) (z : A → X) (hz : Injective z) (f : L → X) :
    (s.filter fun e => z (a e) = f (p e)).card ≤ K*(s.image p).card := by
  classical
  let R := s.filter fun e => z (a e) = f (p e)
  have sub : ∀ e∈R, p e∈s.image p := fun e he => mem_image_of_mem _ (mem_filter.mp he).1
  calc
    R.card = ∑i∈s.image p, (R.filter (fun e => p e = i)).card := card_eq_sum_card_fiberwise sub
    _ ≤ ∑ _i∈s.image p, K := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : (R.filter (fun e => p e = i)).Nonempty
      · obtain ⟨t,ht⟩ := hi
        apply le_trans _ (h (a t) i)
        apply card_le_card
        intro e he
        obtain ⟨hs,hpi⟩ := mem_filter.mp he
        obtain ⟨hse,hepred⟩ := mem_filter.mp hs
        obtain ⟨hts,hpti⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨hse, hz (hepred.trans (by rw [hpi,←hpti,(mem_filter.mp hts).2])),hpi⟩
      · simp [not_nonempty_iff_eq_empty.mp hi]
    _ = K*(s.image p).card := by simp [mul_comm]

end Finite

/-- A coordinate with injectively labelled values cannot be predicted from a
single unary roster at the marked limit. The finite roster need only bound
the number of *used* labels. -/
theorem Returns.avoids {E L A : ℕ→Type*} {X : Type*} [∀n,Fintype (E n)]
    {w : ℕ → ℕ} {V : Ultrafilter (Sigma E)} (h : Returns w V) (hw : Tendsto w atTop atTop)
    (a : ∀n,E n→A n) (p : ∀n,E n→L n) (z : ∀n,A n→X) (hz : ∀n,Injective (z n))
    {K : ℕ} (hK : ∀ᶠ n in atTop, Capped univ (a n) (p n) K)
    (width : ∀ᶠ n in atTop, (univ.image (p n)).card ≤ w n) (f : Sigma L → X) :
    ∀ᶠ m in V, z m.1 (a m.1 m.2) ≠ f (proj p m) := by
  apply h.not_linear hw (C:=K) (fun m => z m.1 (a m.1 m.2) = f (proj p m))
  filter_upwards [hK,width] with n hn hwidth
  exact (hn.predictions (z n) (hz n) (fun i => f ⟨n,i⟩)).trans (Nat.mul_le_mul_left _ hwidth)

section Active
variable {E L A : Type*}

/-- Actual used roster of a role, without spurious inactive labels. -/
abbrev Active (s : Finset E) (p : E→L) := open Classical in ↥(s.image p)

/-- Project retained marks onto their active unary labels. -/
def slot (s : Finset E) (p : E→L) (e : s) : Active s p :=
  ⟨p e, mem_image_of_mem _ e.2⟩

/-- A pair cap survives restricting marks and relabelling the second endpoint
by its membership in the active roster. -/
theorem Capped.active {s t : Finset E} {a : E→A} {p : E→L} {K : ℕ}
    (h : Capped t a p K) (hst : s ⊆ t) : Capped univ (fun e : s => a e) (slot s p) K := by
  classical
  intro x u
  apply le_trans _ (h x u.val)
  refine card_le_card_of_injOn (fun e:s => (e:E)) ?_ Subtype.val_injective.injOn
  intro e he
  simp only [Finset.mem_coe, mem_filter] at he
  have hes := he.2
  exact mem_filter.mpr ⟨hst e.2,hes.1,congrArg Subtype.val hes.2⟩

/-- A pair cap also survives forgetting membership of the mark in the retained
list without changing either unary label type. -/
theorem Capped.restrict {s t : Finset E} {a : E→A} {p : E→L} {K : ℕ}
    (h : Capped t a p K) (hst : s ⊆ t) : Capped univ (fun e:s => a e) (fun e:s => p e) K := by
  classical
  intro x i
  apply le_trans _ (h x i)
  refine card_le_card_of_injOn (fun e:s => (e:E)) ?_ Subtype.val_injective.injOn
  intro e he
  exact mem_filter.mpr ⟨hst e.2,(mem_filter.mp he).2⟩

end Active

section Seeds
variable {E B C : ℕ → Type*} (b : ∀n,E n→B n) (c : ∀n,E n→C n)

/-- Retained *original* marks, together with original witness marks separately
chosen for each active unary site, not chosen jointly by an unrelated mark.
The witnesses themselves need not belong to `H`; all of them are genuine
members of the initial full row type `E n`. -/
structure Selected (r : ℕ) where
  H : ∀ n, Finset (E n)
  seedB : ∀n, Fin r ↪ B n
  seedC : ∀n, Fin r ↪ C n
  witnessB : ∀ n, Active (H n) (b n) → Fin r ↪ E n
  witnessC : ∀ n, Active (H n) (c n) → Fin r ↪ E n
  nearB : ∀ n i j, b n (witnessB n i j)=i.val ∧ c n (witnessB n i j)=seedC n j
  nearC : ∀ n i j, c n (witnessC n i j)=i.val ∧ b n (witnessC n i j)=seedB n j

variable {b c}

/-- Convert mark-indexed witness menus to honest unary-indexed representative
maps. Inactive sites are not assigned fictitious incidences. -/
noncomputable def Selected.ofMarked {r : ℕ} (H : ∀ n, Finset (E n))
    (bs : ∀n, Fin r ↪ B n) (cs : ∀n, Fin r ↪ C n)
    (hB : ∀n, ∀ {e}, e ∈ H n → ∃ t : Fin r ↪ E n, ∀ j, b n (t j)=b n e ∧ c n (t j)=cs n j)
    (hC : ∀n, ∀ {e}, e ∈ H n → ∃ t : Fin r ↪ E n, ∀ j, c n (t j)=c n e ∧ b n (t j)=bs n j) :
    Selected b c r := by
  classical
  have lb (n) (i : Active (H n) (b n)) : ∃t : Fin r ↪ E n, ∀ j, b n (t j)=i.val ∧ c n (t j)=cs n j := by
    obtain ⟨e,he,hbi⟩ := mem_image.mp i.2
    rw [←hbi]; exact hB n he
  have lc (n) (i : Active (H n) (c n)) : ∃t : Fin r ↪ E n, ∀ j, c n (t j)=i.val ∧ b n (t j)=bs n j := by
    obtain ⟨e,he,hci⟩ := mem_image.mp i.2
    rw [←hci]; exact hC n he
  exact ⟨H,bs,cs,fun n i => (lb n i).choose,fun n i => (lc n i).choose,
    fun n i => (lb n i).choose_spec,fun n i => (lc n i).choose_spec⟩

namespace Selected
variable {r : ℕ} (S : Selected b c r)
abbrev Mark := Sigma fun n => ↥(S.H n)
abbrev Left := Sigma fun n => Active (S.H n) (b n)
abbrev Right := Sigma fun n => Active (S.H n) (c n)

def πB : S.Mark → S.Left := proj fun n => slot (S.H n) (b n)
def πC : S.Mark → S.Right := proj fun n => slot (S.H n) (c n)

/-- The row-generic data obtained by internalising this literal subfamily. -/
structure Limit (w : ℕ → ℕ) where
  V : Ultrafilter S.Mark
  returns : Returns w V

namespace Limit
variable {S} {w : ℕ → ℕ} (T : S.Limit w)

/-- Mark filter pushed along the actual left/right vertex of the mark. -/
abbrev VB := T.V.map S.πB
abbrev VC := T.V.map S.πC

theorem diffuseB {A : ℕ → Type*} {X : Type*} (hw : Tendsto w atTop atTop)
    (a : ∀n,E n→A n) (z : ∀n,A n→X) (hz : ∀n,Injective (z n)) {K : ℕ}
    [∀ n, Fintype (E n)] (pair : ∀ n, Capped univ (a n) (b n) K)
    (size : ∀ n, Fintype.card (Active (S.H n) (b n)) ≤ w n) (f : S.Left → X) :
    ∀ᶠ m in T.V, z m.1 (a m.1 m.2.val) ≠ f (S.πB m) := by
  classical
  apply T.returns.avoids hw (fun n (e:S.H n) => a n e.1) _ z hz (K:=K)
  · exact .of_forall fun n => (pair n).active (subset_univ _)
  · exact .of_forall fun n => card_le_univ _ |>.trans (size n)

theorem diffuseC {A : ℕ → Type*} {X : Type*} (hw : Tendsto w atTop atTop)
    (a : ∀n,E n→A n) (z : ∀n,A n→X) (hz : ∀n,Injective (z n)) {K : ℕ}
    [∀ n, Fintype (E n)] (pair : ∀ n, Capped univ (a n) (c n) K)
    (size : ∀ n, Fintype.card (Active (S.H n) (c n)) ≤ w n) (f : S.Right → X) :
    ∀ᶠ m in T.V, z m.1 (a m.1 m.2.val) ≠ f (S.πC m) := by
  classical
  apply T.returns.avoids hw (fun n (e:S.H n) => a n e.1) _ z hz (K:=K)
  · exact .of_forall fun n => (pair n).active (subset_univ _)
  · exact .of_forall fun n => card_le_univ _ |>.trans (size n)

end Limit
end Selected
end Seeds
end Erdos104.MarkRows
