// Posts the upload form to the store, then the form that asks the site to list the file.
document.addEventListener('DOMContentLoaded', function () {
  var f = document.getElementById('upload');
  if (!f) return;
  f.addEventListener('submit', function (e) {
    e.preventDefault();
    fetch(f.action, { method: 'POST', body: new FormData(f) }).then(function (r) {
      if (!r.ok) throw new Error('the store answered ' + r.status);
      document.getElementById('uploaded').submit();
    }).catch(function (err) {
      document.getElementById('status').textContent = err.message;
    });
  });
});
