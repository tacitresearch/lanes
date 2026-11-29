/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Stripe.Payments
public import Lanes.Services.Stripe.Client
public import Lanes.Services.Stripe.IO.Client

/-!
Payments at Stripe: the model of a PaymentIntent, a lifecycle of `Lanes.Effects`, and the
client that makes one and reads its webhooks (`Lanes/Services/Stripe/README.md`).
-/
