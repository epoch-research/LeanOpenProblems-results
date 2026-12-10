import Submission.RemoteGeomPrefix
import Submission.RemoteGeomClip

/-! Finite, unweighted reservoir estimates, including intervals shorter than one
large period. No relation between the interval length and any radix is assumed. -/
noncomputable section
namespace Erdos66.Geom.Remote
open Finset Layout
variable {A : Layout} {s t n S : ℕ} {X : Finset Pair} {U V B : ℕ → ℕ}

abbrev D (A : Layout) (t : ℕ) := P A.M (A.lo t)
abbrev C (A : Layout) (t : ℕ) := P A.M (A.hi t)
abbrev Z (A : Layout) (s t : ℕ) := P A.M (Zidx A s t)
abbrev tailCost (A : Layout) (s t S : ℕ) (V : ℕ → ℕ) (J : ℕ) :=
  Nat.sqrt (2*(S/Z A s t+2)*(span (twoCost A V) (Zidx A s t) (A.hi t)*J))
abbrev rawBound (A : Layout) (s t S : ℕ) (U V : ℕ → ℕ) :=
  lowerCost A s t U V * tailCost A s t S V (S/C A t+2)
abbrev headBound (A : Layout) (s S : ℕ) (U : ℕ → ℕ) :=
  D A s * span (oneCost A U) (A.lo s) (A.hi s) * (S/C A s+2)
abbrev oldBound (A : Layout) (s t : ℕ) (U B : ℕ → ℕ) := oldOnly A s t U * ov A s t (twoCost A B)
abbrev bigBound (A : Layout) (s t S : ℕ) (V : ℕ → ℕ) := ov A s t (twoCost A V) * tailCost A s t S V 1

lemma to_edges (hx : X ⊆ dyad A s t n S) : X ⊆ A.edges s t n := fun _ hz => (mem_dyad.mp (hx hz)).1

lemma reflected {z : Pair} (hz : z ∈ dyad A s t n S) : n-2*S ≤ z.2 ∧ z.2 ≤ n-2*S+S := by
  obtain ⟨he,hl,hh⟩ := mem_dyad.mp hz; have := (A.mem_edges.mp he).1; omega

/-- The clipping length is computed after fixing the *actual* lower residue.
`J` counts distinct (uncompressed) whole-window top quotients of the big endpoint. -/
theorem count_at_top (h : Windows A s t) (hb : LocalBounds A U V B) (hx : X ⊆ dyad A s t n S) (F J : ℕ)
    (hF : (X.image (modL A (Zidx A s t))).card ≤ F)
    (hJ : (X.image (fun z => z.2/C A t)).card ≤ J) : X.card ≤ F * tailCost A s t S V J := by
  let g := modL A (Zidx A s t)
  have hn := edges_sums (to_edges hx)
  rw [mul_comm F]
  apply (card_le_mul_card_image (f:=g) X _ ?_).trans (Nat.mul_le_mul_left _ hF)
  intro r hr; obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
  let Q := X.filter (fun w => g w = g z)
  let Y := Q.image Prod.snd
  have hq : Q ⊆ X := filter_subset _ _
  have hs : Q.card=Y.card := (card_image_of_injOn ((snd_inj hn).mono hq)).symm
  change Q.card ≤ _; rw [hs]
  apply suffix_clip hb (le_max_right ..) (max_le h.hi h.wt) (a:=n-2*S) (r:=z.2%Z A s t)
  · intro b hby; obtain ⟨w,hw,rfl⟩ := mem_image.mp hby; have H := A.mem_edges.mp (to_edges hx (hq hw))
    exact ⟨H.2.2.1,H.2.2.2.2⟩
  · intro b hby; obtain ⟨w,hw,rfl⟩ := mem_image.mp hby
    exact congrArg Prod.snd (pref_of_left hn hz (hq hw) (mem_filter.mp hw).2)
  · intro b hby; obtain ⟨w,hw,rfl⟩ := mem_image.mp hby; exact reflected (hx (hq hw))
  · apply (card_le_card ?_).trans hJ
    intro q hq'; obtain ⟨b,hbY,rfl⟩ := mem_image.mp hq'
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hbY
    exact mem_image_of_mem (fun u : Pair => u.2/C A t) (hq hw)

theorem raw_count (h : Windows A s t) (hb : LocalBounds A U V B) (hx : X ⊆ dyad A s t n S) :
    X.card ≤ rawBound A s t S U V := by
  apply count_at_top h hb hx _ _ (lower_prefix h hb (to_edges hx))
  change (X.image ((fun b => b/C A t) ∘ Prod.snd)).card ≤ _
  rw [← image_image]
  apply top_count (a:=n-2*S); intro b hb'; obtain ⟨z,hz,rfl⟩ := mem_image.mp hb'; exact reflected (hx hz)

/-- For very short small ends do not use the large-mask density at all. -/
theorem head_count (h : Windows A s t) (hb : LocalBounds A U V B) (hx : X ⊆ dyad A s t n S) :
    X.card ≤ headBound A s S U := by
  have he := to_edges hx
  apply (finish (edges_sums he) A (A.hi s)).trans (Nat.mul_le_mul
    (prefix_bound h.ws _ (univ_bottom A X _) (fun f hl hr => branch_old hb he ⟨hl,hr⟩)) ?_)
  change (X.image ((fun a => a/C A s) ∘ Prod.fst)).card ≤ _
  rw [← image_image]
  apply top_count (a:=S); intro b hb'; obtain ⟨z,hz,rfl⟩ := mem_image.mp hb'
  obtain ⟨_,hl,hu⟩ := mem_dyad.mp (hx hz); exact ⟨hl,by omega⟩

/-- At a fixed big key the suffix has exactly one possible top, even for long dyads. -/
theorem big_key (h : Windows A s t) (hb : LocalBounds A U V B) (hx : X ⊆ dyad A s t n S)
    (v : Key) (hv : ∀ z ∈ X, A.keyAt t z.2=v) : X.card ≤ bigBound A s t S V := by
  have he := to_edges hx
  exact count_at_top h hb hx _ _ (above_big_bottom h he v hv _ (fun _ hf => branch_two hb he hf))
    (single_image fun z hz w hw => key_quo h.wt ((hv z hz).trans (hv w hw).symm))

end Erdos66.Geom.Remote
