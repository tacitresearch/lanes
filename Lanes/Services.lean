/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes
public import Lanes.Services.Oidc
public import Lanes.Services.Postgres
public import Lanes.Services.Postgres.ConnSound
public import Lanes.Services.Postgres.CoreMachineSound
public import Lanes.Services.Postgres.EngineStateSound
public import Lanes.Services.Postgres.LiveSound
public import Lanes.Services.Postgres.MessageSound
public import Lanes.Services.Redis
public import Lanes.Services.Redis.Model
public import Lanes.Services.Redis.RespSound
public import Lanes.Services.Redis.ConnSound
public import Lanes.Services.S3
public import Lanes.Services.S3.Model
public import Lanes.Services.S3.MultipartModel
public import Lanes.Services.S3.MultipartSound
public import Lanes.Services.S3.PostSound

/-!
Every service, with its soundness theorems (`Lanes/Services/README.md`). `import Lanes` leaves
the services out: an application imports the ones it calls, such as `Lanes.Services.Postgres`,
and Lake builds only those. A service imports the core; the core never imports a service (lint
`layering`).
-/
