import Submission.Chain.DecodeCatalogue
import Submission.Chain.DecodeIntervals

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Clean count for a typed short-pin chain (§3)

`decode_contra` is the interval-transfer endpoint. `decode_scale_bound` states
the count without assuming any strip exponent. The density lower bound is for
the specified orientation of the whole tree in the very same host sequence in
which the positioned paths and interval guards are tested.
-/
namespace SC
open Finset Filter TreeCount
open scoped Classical
noncomputable section
namespace Decode

variable {W : World} {G : Seq} {k l h : ℕ} {m : ℕ → ℕ} {o : Bool}
local notation "T" => chain k m l h

/-- There is a single finite amplitude cutoff after which the surviving whole
rows still have typed tree order. The coefficient uses the tree lower bound,
not the cutoff or any residual fiber bound. -/
theorem survivors_abundant (hk : 2≤k) (hh : 0<h) (dense : W.Dense G) (bounded : W.Bounded G)
    (paths : AllSmall W G k) (guards : ∀ L b, Within l h L b → W.Negl G (intGuard k m l h L b) o) :
    ∃ M C : ℕ, 0<C ∧ ∀ᶠ i in W.u.toFilter,
      W.n i*W.d i^(T).edges.card ≤ C*(survivors (catalogue (m:=m) (a:=l) hk hh o) (G i) M).card := by
  have tree : (T).Tree := chain_tree hk hh
  obtain ⟨C,hC,lower⟩ := tree_abundant dense bounded tree o
  let p := catalogue (m:=m) (a:=l) hk hh o
  obtain ⟨M,drop⟩ := negligible_extensions tree bounded p (catalogue_negl hk hh paths guards) (2*C)
  refine ⟨M,2*C,by omega,?_⟩; filter_upwards [lower,drop] with i lo err
  let F := survivors p (G i) M
  let R := rows T (G i) o
  have eq := card_sdiff_add_card_eq_card (show F⊆R from filter_subset ..)
  change W.n i*W.d i^(T).edges.card ≤ C*R.card at lo
  change 2*C*(R \ F).card ≤ W.n i*W.d i^(T).edges.card at err
  change W.n i*W.d i^(T).edges.card ≤ 2*C*F.card
  rw [← eq] at lo
  nlinarith only [Nat.mul_le_mul_left 2 lo,err]

end Decode
open Decode

/-- Negligibility of all positioned pieces forces the *opposite* of strip
excess on the whole interval. No assumptions on smaller strip exponents. -/
theorem decode_scale_bound {W : World} {G : Seq} {k l h : ℕ} {m : ℕ → ℕ} {o : Bool}
    (hk : 2≤k) (hh : 0<h) (dense : W.Dense G) (bounded : W.Bounded G) (paths : AllSmall W G k)
    (guards : ∀ L b, Within l h L b → W.Negl G (intGuard k m l h L b) o) :
    ∃ C : ℕ, ∀ᶠ i in W.u.toFilter, W.d i^wholeEdges k m l h ≤ C*W.n i^(cuts m l h-1) := by
  let T := chain k m l h
  obtain ⟨M,C,_,mass⟩ := survivors_abundant hk hh dense bounded paths guards
  obtain ⟨A,cap⟩ := Long.lit_cap (fun _ _ ↦ M) k
  let B := (budget T.verts.card M A h)^T.verts.card
  refine ⟨C*B,?_⟩; filter_upwards [mass,bounded,W.npos] with i lo hb hn
  let F := survivors (catalogue (m:=m) (a:=l) hk hh o) (G i) M
  have count : F.card ≤ (G i).verts.card^T.roots.card * B :=
    clean_count hk hh cap (fun _ hf ↦ survivors_clean hk hh hf)
  have ub : F.card ≤ W.n i ^ cuts m l h * B := count.trans
    (by simpa only [T,chain_roots_card hk hh] using Nat.mul_le_mul_right B (Nat.pow_le_pow_left hb.1 (cuts m l h)))
  rw [chain_edges_card hk hh] at lo
  have hc : 1≤cuts m l h := by unfold cuts; omega
  have pow : W.n i^(cuts m l h-1)*W.n i = W.n i^cuts m l h := by
    rw [← pow_succ, Nat.sub_add_cancel hc]
  apply Nat.le_of_mul_le_mul_left (c:=W.n i) _ hn
  calc
    _ ≤ C*F.card := lo
    _ ≤ C*(W.n i^cuts m l h*B) := Nat.mul_le_mul_left C ub
    _ = _ := by rw [← pow]; ring

/-- Clean-count contradiction for one prescribed orientation of a whole interval.
The guard hypothesis includes the full interval, with both boundary flags off. -/
theorem decode_contra {W : World} {G : Seq} {k l h : ℕ} {m : ℕ → ℕ} {o : Bool}
    (hk : 2≤k) (hh : 0<h) (dense : W.Dense G) (bounded : W.Bounded G) (paths : AllSmall W G k)
    (guards : ∀ L b, Within l h L b → W.Negl G (intGuard k m l h L b) o)
    (strip : StripFit W k m l h) : False := by
  obtain ⟨C,bound⟩ := decode_scale_bound hk hh dense bounded paths guards
  obtain ⟨i,le,lt⟩ := (bound.and (strip l h ⟨le_rfl,hh,le_rfl⟩ C)).exists
  exact (not_lt_of_ge le) lt

end
end SC
