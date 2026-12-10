import Submission.RowsTemplates
import Submission.Data

/-!
# Four equidistant targets at every index

For the first period the table below supplies target indices. We check their
addresses against the exact row templates, as well as injectivity and avoidance
of the source index. A common rotation then transports the entire embedding.
-/

namespace E97Cert
open Complex (normSq)

namespace Rows

private def address (n : ℕ) : Address := ((n/224)%3, label n)

private theorem vertex_address (n : ℕ) : vertex n = point (address n) := by
  simp only [vertex, point, address]

private def select (p : Label) : Template :=
  let (j,k,a) := p
  if j < 2 then .center j k a else if k = 0 then .hub j else
  if a = 2 ∨ a = 4 ∨ a = 5 ∨ a = 6 then .nonpin k a else .leaf j k a

/-- The four target columns of `representatives.tsv`, in the order of `code`. -/
private def indices : Array (Fin 4 → Fin 672) := #[
  four 224 448 470 444, four 225 449 466 432, four 226 450 468 426, four 227 451 473 423,
  four 228 452 469 411, four 229 453 472 406, four 230 454 470 396, four 231 455 466 384,
  four 232 456 468 378, four 233 457 473 375, four 234 458 469 363, four 235 459 472 358,
  four 236 460 470 347, four 237 461 466 334, four 238 462 468 327, four 239 463 473 323,
  four 240 464 469 310, four 241 465 472 304, four 342 455 506 237, four 247 246 242 468,
  four 333 456 500 238, four 315 458 485 240, four 351 454 518 236, four 243 249 245 472,
  four 306 459 480 241, four 324 457 497 239, four 250 474 242 251, four 255 254 250 476,
  four 252 476 244 251, four 253 477 245 255, four 254 478 246 251, four 251 257 253 480,
  four 256 480 248 255, four 257 481 249 255, four 258 482 242 259, four 263 262 258 484,
  four 260 484 244 259, four 261 485 245 263, four 262 486 246 259, four 259 265 261 488,
  four 264 488 248 263, four 265 489 249 263, four 266 490 242 267, four 271 270 266 492,
  four 268 492 244 267, four 269 493 245 271, four 270 494 246 267, four 267 273 269 496,
  four 272 496 248 271, four 273 497 249 271, four 274 498 242 275, four 279 278 274 500,
  four 276 500 244 275, four 277 501 245 279, four 278 502 246 275, four 275 281 277 504,
  four 280 504 248 279, four 281 505 249 279, four 282 506 242 283, four 287 286 282 508,
  four 284 508 244 283, four 285 509 245 287, four 286 510 246 283, four 283 289 285 512,
  four 288 512 248 287, four 289 513 249 287, four 290 514 242 291, four 295 294 290 516,
  four 292 516 244 291, four 293 517 245 295, four 294 518 246 291, four 291 297 293 520,
  four 296 520 248 295, four 297 521 249 295, four 298 522 242 299, four 303 302 298 524,
  four 300 524 244 299, four 301 525 245 303, four 302 526 246 299, four 299 305 301 528,
  four 304 528 248 303, four 305 529 249 303, four 306 530 248 453, four 307 531 242 308,
  four 312 311 307 533, four 309 533 244 308, four 310 534 245 312, four 311 535 246 308,
  four 308 314 310 537, four 313 537 248 312, four 314 538 249 312, four 315 539 245 452,
  four 316 540 242 317, four 321 320 316 542, four 318 542 244 317, four 319 543 245 321,
  four 320 544 246 317, four 317 323 319 546, four 322 546 248 321, four 323 547 249 321,
  four 324 548 249 451, four 325 549 242 326, four 330 329 325 551, four 327 551 244 326,
  four 328 552 245 330, four 329 553 246 326, four 326 332 328 555, four 331 555 248 330,
  four 332 556 249 330, four 333 557 244 450, four 334 558 242 335, four 339 338 334 560,
  four 336 560 244 335, four 337 561 245 339, four 338 562 246 335, four 335 341 337 564,
  four 340 564 248 339, four 341 565 249 339, four 342 566 242 449, four 343 567 242 344,
  four 348 347 343 569, four 345 569 244 344, four 346 570 245 348, four 347 571 246 344,
  four 344 350 346 573, four 349 573 248 348, four 350 574 249 348, four 351 575 246 448,
  four 352 576 242 353, four 357 356 352 578, four 354 578 244 353, four 355 579 245 357,
  four 356 580 246 353, four 353 359 355 582, four 358 582 248 357, four 359 583 249 357,
  four 360 584 242 361, four 365 364 360 586, four 362 586 244 361, four 363 587 245 365,
  four 364 588 246 361, four 361 367 363 590, four 366 590 248 365, four 367 591 249 365,
  four 368 592 242 369, four 373 372 368 594, four 370 594 244 369, four 371 595 245 373,
  four 372 596 246 369, four 369 375 371 598, four 374 598 248 373, four 375 599 249 373,
  four 376 600 242 377, four 381 380 376 602, four 378 602 244 377, four 379 603 245 381,
  four 380 604 246 377, four 377 383 379 606, four 382 606 248 381, four 383 607 249 381,
  four 384 608 242 385, four 389 388 384 610, four 386 610 244 385, four 387 611 245 389,
  four 388 612 246 385, four 385 391 387 614, four 390 614 248 389, four 391 615 249 389,
  four 392 616 242 393, four 397 396 392 618, four 394 618 244 393, four 395 619 245 397,
  four 396 620 246 393, four 393 399 395 622, four 398 622 248 397, four 399 623 249 397,
  four 400 624 242 401, four 405 404 400 626, four 402 626 244 401, four 403 627 245 405,
  four 404 628 246 401, four 401 407 403 630, four 406 630 248 405, four 407 631 249 405,
  four 408 632 242 409, four 413 412 408 634, four 410 634 244 409, four 411 635 245 413,
  four 412 636 246 409, four 409 415 411 638, four 414 638 248 413, four 415 639 249 413,
  four 416 640 242 417, four 421 420 416 642, four 418 642 244 417, four 419 643 245 421,
  four 420 644 246 417, four 417 423 419 646, four 422 646 248 421, four 423 647 249 421,
  four 424 648 242 425, four 429 428 424 650, four 426 650 244 425, four 427 651 245 429,
  four 428 652 246 425, four 425 431 427 654, four 430 654 248 429, four 431 655 249 429,
  four 432 656 242 433, four 437 436 432 658, four 434 658 244 433, four 435 659 245 437,
  four 436 660 246 433, four 433 439 435 662, four 438 662 248 437, four 439 663 249 437,
  four 440 664 242 441, four 445 444 440 666, four 442 666 244 441, four 443 667 245 445,
  four 444 668 246 441, four 441 447 443 670, four 446 670 248 445, four 447 671 249 445
]

private abbrev Matches (b : ℕ) (s : Template) (t : Fin 4 → Fin 672) : Prop :=
  s.Valid ∧ address b = (0,s.source) ∧ (∀ j, address (t j) = s.targets j) ∧
    Function.Injective t ∧ ∀ j, (t j).val ≠ b

-- This decision uses only integers (indices, labels, and template parameters).
set_option maxRecDepth 4096 in
private theorem checked : ∀ b < 224, Matches b (select (label b)) indices[b]! := by decide +kernel

private theorem ofMatch (b : Fin 672) (s : Template) (t : Fin 4 → Fin 672) (h : Matches b s t) :
    ∃ e : Fin 4 ↪ Fin 672, (∀ j, e j ≠ b) ∧
      ∀ j, normSq (vertex b - vertex (e j)) = normSq (vertex b - vertex (e 0)) := by
  obtain ⟨hs, hsrc, htar, hinj, hne⟩ := h
  obtain ⟨r, hr⟩ := s.commonRadius hs
  have hd (j : Fin 4) : normSq (vertex b - vertex (t j)) = r := by
    simpa only [vertex_address, hsrc, htar] using hr j
  exact ⟨⟨t, hinj⟩, fun j h => hne j (congrArg Fin.val h), fun j => (hd j).trans (hd 0).symm⟩

/-- Addition of this offset in `Fin 672` is the cyclic shift of the indices. -/
private def offset (o : Fin 3) : Fin 672 := ⟨o.val*224, by have := o.isLt; omega⟩

private theorem vertex_add (x : Fin 672) (o : Fin 3) :
    vertex (x + offset o : Fin 672) = rot o.val * vertex x := by
  have hp : (x + offset o).val % 224 = x.val % 224 := by
    change (x.val + o.val*224)%672%224 = x.val%224
    omega
  have ho : ((x + offset o).val / 224) % 3 = (o.val + (x.val / 224)%3)%3 := by
    change (((x.val + o.val*224)%672)/224)%3 = _
    omega
  have hl : label (x + offset o).val = label x.val := by unfold label; rw [hp]
  unfold vertex site
  rw [hl, ho, ← rot_mul _ _ o.isLt (Nat.mod_lt _ (by decide)), mul_assoc]

end Rows

open Rows in
/-- Each of the 672 vertices has four distinct other indices at one squared distance. -/
theorem quartet (i : Fin 672) : ∃ t : Fin 4 ↪ Fin 672, (∀ j, t j ≠ i) ∧
    ∀ j, normSq (vertex i - vertex (t j)) = normSq (vertex i - vertex (t 0)) := by
  let b : Fin 672 := ⟨i.val%224, by omega⟩
  let o : Fin 3 := ⟨i.val/224, by have := i.isLt; omega⟩
  have hb : b.val < 224 := Nat.mod_lt _ (by decide)
  obtain ⟨t, ht, he⟩ := ofMatch b _ _ (checked b hb)
  have hi : b + offset o = i := by
    apply Fin.ext
    change (i.val%224 + (i.val/224)*224)%672 = i.val
    have := i.isLt; omega
  let e : Fin 4 ↪ Fin 672 := ⟨fun j => t j + offset o, fun _ _ h => t.injective (add_right_cancel h)⟩
  refine ⟨e, ?_, ?_⟩
  · intro j h
    exact ht j (add_right_cancel ((show t j + offset o = i from h).trans hi.symm))
  · intro j
    change normSq (vertex i - vertex (t j + offset o : Fin 672)) =
      normSq (vertex i - vertex (t 0 + offset o : Fin 672))
    rw [← hi]
    simpa only [vertex_add, normSq_rot_sub] using he j

end E97Cert
