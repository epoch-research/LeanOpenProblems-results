import Submission.Chain.DecodeCut

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The blocker recurrence for all nonempty interval guards of one ambient tree,
and its consequence for the number of surviving full embeddings. -/
namespace SC.Decode
open Finset TreeCount
open scoped Classical
noncomputable section

/-- `V` bounds the number of possible private hit roles; `M*V` bounds the
number of host blocker labels. The final factors pay for exposing a site and
then decoding from a smaller guard or a positioned long path. -/
def budget (V M A : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => V*(M*V)*((A+1)*(budget V M A n+A+1))

variable {k a b : ℕ} {m : ℕ → ℕ} {H : Host} {o : Bool} {M A : ℕ}
local notation "T" => chain k m a b

/-- Fixed-root residual bound, uniform in the host and in the values of the roots. -/
theorem interval_cap (hk : 2≤k) (hb : 0<b) (cap : PathCap k M A) (n : ℕ) :
    ∀ l h, Within a b l h → h≤n → IntervalCap k m a b H o M l h (budget (T).verts.card M A n) := by
  induction n with
  | zero => intro l h w hn; have := w.2.1; omega
  | succ n ih =>
    intro l h w hn F clean roots z hz
    let Q := intGuard k m a b l h
    let V := (T).verts.card
    let B := budget V M A n
    have smaller (L s : ℕ) (ws : Within l h L s) (lt : s<h) : IntervalCap k m a b H o M L s B :=
      ih _ _ (w.trans ws) (by omega)
    obtain ⟨U,hu,hit⟩ := blocker (P:=Q) (fun f hf ↦ guard_fit_chain w (row_fits (clean f hf).row)) roots
      (fun f hf ↦ (clean f hf).guard l h w)
    have size : Q.inner.card ≤ V := card_le_card (sdiff_subset.trans (intGuard_sub_chain w).1)
    let I := Q.inner ×ˢ U
    let piece (p : ℕ × ℕ) := slice F p.1 p.2
    have cover (f : Lab) (hf : f∈F) : ∃ p∈I, f∈piece p := by
      obtain ⟨x,hx,hy⟩ := hit f hf
      exact ⟨(x,f x),mem_product.mpr ⟨hx,hy⟩,mem_filter.mpr ⟨hf,rfl⟩⟩
    have one (p : ℕ × ℕ) (hp : p∈I) : (labels (piece p) z).card ≤ (A+1)*(B+A+1) :=
      pinned_labels hk (chain_tree hk hb).1 w cap smaller (fun f hf ↦ clean f (mem_filter.mp hf).1)
        (fun x hx ↦ (roots x hx).mono (filter_subset ..)) (mem_product.mp hp).1 (slice_fixed F p.1 p.2) hz
    have cnt := labels_cover I piece cover one
    change (labels F z).card ≤ (Q.inner ×ˢ U).card * _ at cnt
    rw [card_product] at cnt
    exact cnt.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul size (hu.trans (Nat.mul_le_mul_left _ size))))

/-- At fixed full roots, coordinate menus give an explicit bound to the power
`|V(T)|`; the root prescriptions themselves cost at most `|V(H)|^|roots(T)|`. -/
theorem clean_count (hk : 2≤k) (hb : 0<b) (cap : PathCap k M A) {F : Finset Lab}
    (clean : ∀ f∈F, CleanRow k m a b H o M f) :
    F.card ≤ H.verts.card^(T).roots.card * (budget (T).verts.card M A b)^(T).verts.card := by
  have tree : (T).Tree := chain_tree hk hb
  have w : Within a b a b := ⟨le_rfl,hb,le_rfl⟩
  let key := restrict (T).roots
  have count := fiber_upper F key (maps (T).roots H.verts) (m:=(budget (T).verts.card M A b)^(T).verts.card)
    (fun f hf ↦ restrict_mem_maps fun x hx ↦ ((row_fits (clean f hf).row).2.1 _ (tree.1.1 hx)).1) (by
      intro g _
      let S := F.filter (fun f ↦ key f=g)
      have clean' (f : Lab) (hf : f∈S) := clean f (mem_filter.mp hf).1
      have fixed (x : ℕ) (hx : x∈(T).roots) : Fixed S x := by
        intro f hf u hu
        have eq : key f=key u := (mem_filter.mp hf).2.trans (mem_filter.mp hu).2.symm
        simpa only [key,restrict_at hx] using congrFun eq x
      apply rows_le_menus (fun f hf ↦ (clean' f hf).row)
      have bound := interval_cap (H:=H) (o:=o) (m:=m) hk hb cap b a b w le_rfl S clean'
      simpa only [intGuard_full] using bound (by simpa only [intGuard_full] using fixed))
  exact count.trans (Nat.mul_le_mul_right _ (maps_card_le ..))

end
end SC.Decode
