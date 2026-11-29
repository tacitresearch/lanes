/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Mail.Basic
public import Lanes.Lib.Mail.Address
public import Lanes.Lib.Mail.Message
public import Lanes.Lib.Mail.Smtp
public import Lanes.Lib.Mail.IO.Smtp
public import Lanes.Lib.Mail.Outbox

/-!
# Mail

Messages of RFC 5322 written for any relay (`Lanes/Lib/Mail/Message.lean`), addresses read with
their names (`Lanes/Lib/Mail/Address.lean`), an SMTP client
(`Lanes/Lib/Mail/Smtp.lean`, its IO in `Lanes/Lib/Mail/IO/Smtp.lean`) and its adapter for an
outbox (`Lanes/Lib/Mail/Outbox.lean`). A root of its own, not in `import Lanes`: a program that
sends no mail builds none of it. In the web package (`LanesCli/Layers.lean`), as the adapter
is.
-/
