// Posts an upload form to the store, then submits the form its data-then names, which asks the
// shelf to list the file; a failure is written into the element its data-status names.
document.addEventListener('DOMContentLoaded', function () {
  document.querySelectorAll('form[data-then]').forEach(function (f) {
    f.addEventListener('submit', function (e) {
      e.preventDefault();
      fetch(f.action, { method: 'POST', body: new FormData(f) }).then(function (r) {
        if (!r.ok) throw new Error('the store answered ' + r.status);
        document.getElementById(f.dataset.then).submit();
      }).catch(function (err) {
        document.getElementById(f.dataset.status).textContent = err.message;
      });
    });
  });
});
